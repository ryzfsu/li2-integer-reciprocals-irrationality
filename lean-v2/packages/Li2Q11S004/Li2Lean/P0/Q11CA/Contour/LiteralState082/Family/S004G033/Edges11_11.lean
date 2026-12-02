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
def q11EdgeS004G033082F02U : Rat := ((1762229470665793689581 : Rat) / 409946365931480845000)
def q11EdgeS004G033082F02LogArgument : Rat := ((3265145984652193015402777791225880987955561 : Rat) / 168056022940427598817413414601914025000000)
def q11EdgeS004G033082F02AtanArgument : Rat := ((1762229470665793689581 : Rat) / 399616412787500000000)
theorem q11EdgeS004G033082F02U_exact : q11EdgeS004G033082X + frequencyEdge 2 = q11EdgeS004G033082F02U := by
  have hBridge1 : q11EdgeS004G033082X = N3.frac (737363555837091577081) (409946365931480845000) := rfl
  have hBridge2 : frequencyEdge 2 = N3.frac (5) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (409946365931480845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (409946365931480845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((737363555837091577081 : Int) * 2 + (5 : Int) * 409946365931480845000) * (409946365931480845000 : Int) = (1762229470665793689581 : Int) * 409946365931480845000 * 2 := rfl
  have hBridge7 : (q11EdgeS004G033082X + frequencyEdge 2) = N3.frac (1762229470665793689581) (409946365931480845000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS004G033082F02U = N3.frac (1762229470665793689581) (409946365931480845000) := rfl
  have hInt9 : (409946365931480845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (409946365931480845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1762229470665793689581 : Int) * 409946365931480845000 = (1762229470665793689581 : Int) * 409946365931480845000 := rfl
  have hBridge12 : (q11EdgeS004G033082X + frequencyEdge 2) = q11EdgeS004G033082F02U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS004G033082F02LogArgument_exact : q11EdgeS004G033082F02U ^ 2 + q11EdgeS004G033082Y ^ 2 = q11EdgeS004G033082F02LogArgument := by
  have hBridge1 : q11EdgeS004G033082F02U = N3.frac (1762229470665793689581) (409946365931480845000) := rfl
  have hInt2 : (409946365931480845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (409946365931480845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (168056022940427598817413414601914025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1762229470665793689581 : Int) * (1762229470665793689581 : Int) * (168056022940427598817413414601914025000000 : Int) = (3105452707283043421882621541225880987955561 : Int) * 409946365931480845000 * 409946365931480845000 := rfl
  have hBridge6 : (q11EdgeS004G033082F02U * q11EdgeS004G033082F02U) = N3.frac (3105452707283043421882621541225880987955561) (168056022940427598817413414601914025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G033082F02U ^ 2) = (q11EdgeS004G033082F02U * q11EdgeS004G033082F02U) := pow_two q11EdgeS004G033082F02U
  have hBridge8 : (q11EdgeS004G033082F02U ^ 2) = N3.frac (3105452707283043421882621541225880987955561) (168056022940427598817413414601914025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((3105452707283043421882621541225880987955561 : Int) * 6722240917617103952696536584076561 + (6387731094765983740806250000000000 : Int) * 168056022940427598817413414601914025000000) * (168056022940427598817413414601914025000000 : Int) = (3265145984652193015402777791225880987955561 : Int) * 168056022940427598817413414601914025000000 * 6722240917617103952696536584076561 := rfl
  have hBridge21 : ((q11EdgeS004G033082F02U ^ 2) + (q11EdgeS004G033082Y ^ 2)) = N3.frac (3265145984652193015402777791225880987955561) (168056022940427598817413414601914025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G033082F02LogArgument = N3.frac (3265145984652193015402777791225880987955561) (168056022940427598817413414601914025000000) := rfl
  have hInt23 : (168056022940427598817413414601914025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (168056022940427598817413414601914025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3265145984652193015402777791225880987955561 : Int) * 168056022940427598817413414601914025000000 = (3265145984652193015402777791225880987955561 : Int) * 168056022940427598817413414601914025000000 := rfl
  have hBridge26 : ((q11EdgeS004G033082F02U ^ 2) + (q11EdgeS004G033082Y ^ 2)) = q11EdgeS004G033082F02LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G033082F02AtanArgument_exact : q11EdgeS004G033082F02U / q11EdgeS004G033082Y = q11EdgeS004G033082F02AtanArgument := by
  have hBridge1 : q11EdgeS004G033082F02U = N3.frac (1762229470665793689581) (409946365931480845000) := rfl
  have hBridge2 : q11EdgeS004G033082Y = N3.frac (79923282557500000) (81989273186296169) := rfl
  have hInt3 : (409946365931480845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (81989273186296169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (399616412787500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (79923282557500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1762229470665793689581 : Int) * 81989273186296169 * (399616412787500000000 : Int) = (1762229470665793689581 : Int) * 409946365931480845000 * (79923282557500000 : Int) := rfl
  have hBridge8 : (q11EdgeS004G033082F02U / q11EdgeS004G033082Y) = N3.frac (1762229470665793689581) (399616412787500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G033082F02AtanArgument = N3.frac (1762229470665793689581) (399616412787500000000) := rfl
  have hInt10 : (399616412787500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (399616412787500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1762229470665793689581 : Int) * 399616412787500000000 = (1762229470665793689581 : Int) * 399616412787500000000 := rfl
  have hBridge13 : (q11EdgeS004G033082F02U / q11EdgeS004G033082Y) = q11EdgeS004G033082F02AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G033082F02LogK : Int := 4
def q11EdgeS004G033082F02LogDown : Rat := ((1335144790445 : Rat) / 1099511627776)
def q11EdgeS004G033082F02LogUp : Rat := ((667572395223 : Rat) / 549755813888)
def q11EdgeS004G033082F02LogY : Rat := ((235633162669 : Rat) / 2434656418221)
theorem q11EdgeS004G033082F02LogK_exact : logRed q11EdgeS004G033082F02LogArgument = q11EdgeS004G033082F02LogK := by
  have hBridge1 : q11EdgeS004G033082F02LogArgument = N3.frac (3265145984652193015402777791225880987955561) (168056022940427598817413414601914025000000) := rfl
  have hInt2 : (168056022940427598817413414601914025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-80281103738910213256273176757363834297959 : Int) * 3265145984652193015402777791225880987955561 + (1559774644967460424682756577675388797493645 : Int) * 168056022940427598817413414601914025000000 = 1 := rfl
  have hBridge4 : q11EdgeS004G033082F02LogArgument.num = (3265145984652193015402777791225880987955561 : Int) ∧ q11EdgeS004G033082F02LogArgument.den = (168056022940427598817413414601914025000000 : Nat) := N3.canonical hInt2 (-80281103738910213256273176757363834297959) (1559774644967460424682756577675388797493645) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 141 ≤ 3265145984652193015402777791225880987955561 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (3265145984652193015402777791225880987955561 : Nat) < 2 ^ (141 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 3265145984652193015402777791225880987955561 = 141 := N3.log2 hInt5 hInt6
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
  have hInt21 : (3265145984652193015402777791225880987955561 : Int) * 1 * (5377792734093683162157229267261248800000000 : Int) = (3265145984652193015402777791225880987955561 : Int) * 168056022940427598817413414601914025000000 * (32 : Int) := rfl
  have hBridge22 : (q11EdgeS004G033082F02LogArgument / pow2z (5 : Int)) = N3.frac (3265145984652193015402777791225880987955561) (5377792734093683162157229267261248800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt41 : (3265145984652193015402777791225880987955561 : Int) * 3 ≤ (4 : Int) * 5377792734093683162157229267261248800000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 11715732982418153602420583695367352236133317 rfl
  have hBridge42 : (q11EdgeS004G033082F02LogArgument / pow2z (5 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (5377792734093683162157229267261248800000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5377792734093683162157229267261248799999999 rfl
  have hInt44 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt45 : (3265145984652193015402777791225880987955561 : Int) * 3 < (2 : Int) * 5377792734093683162157229267261248800000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 960147514230787278106125160844854636133316 rfl
  have hBridge46 : (q11EdgeS004G033082F02LogArgument / pow2z (5 : Int)) < ((2 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge38] using N3.lt hInt43 hInt44 hInt45
  have hInt47 : (141 : Int) - 136 = 5 := rfl
  have he : (Nat.log2 q11EdgeS004G033082F02LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G033082F02LogArgument.den : Int) = 5 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 3265145984652193015402777791225880987955561 : Int) - (Nat.log2 168056022940427598817413414601914025000000 : Int)) = 5
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_lower q11EdgeS004G033082F02LogArgument 5 he hBridge42 hBridge46
theorem q11EdgeS004G033082F02LogDown_exact : rdn (q11EdgeS004G033082F02LogArgument / pow2z q11EdgeS004G033082F02LogK) = q11EdgeS004G033082F02LogDown := by
  have hBridge1 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt2 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt3 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge4 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (4 : Int) = (16 : Rat) := hBridge4
  have hBridge6 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G033082F02LogK = pow2z (4 : Int) := by simp only [q11EdgeS004G033082F02LogK]
  have hBridge8 : pow2z q11EdgeS004G033082F02LogK = N3.frac (16) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G033082F02LogArgument = N3.frac (3265145984652193015402777791225880987955561) (168056022940427598817413414601914025000000) := rfl
  have hInt10 : (168056022940427598817413414601914025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (2688896367046841581078614633630624400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3265145984652193015402777791225880987955561 : Int) * 1 * (2688896367046841581078614633630624400000000 : Int) = (3265145984652193015402777791225880987955561 : Int) * 168056022940427598817413414601914025000000 * (16 : Int) := rfl
  have hBridge15 : (q11EdgeS004G033082F02LogArgument / pow2z q11EdgeS004G033082F02LogK) = N3.frac (3265145984652193015402777791225880987955561) (2688896367046841581078614633630624400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (2688896367046841581078614633630624400000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1335144790445 : Int) * 2688896367046841581078614633630624400000000 ≤ (3265145984652193015402777791225880987955561 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2125949305326637413119831494166067461262336 rfl
  have hInt18 : (3265145984652193015402777791225880987955561 : Int) * 1099511627776 < ((1335144790445 : Int)+1) * 2688896367046841581078614633630624400000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 562947061720204167958783139464556938737663 rfl
  have hBridge19 : (rdn (q11EdgeS004G033082F02LogArgument / pow2z q11EdgeS004G033082F02LogK)) = N3.frac (1335144790445) 1099511627776 := root129_rdn_cert (1335144790445 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G033082F02LogDown = N3.frac (1335144790445) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1335144790445 : Int) * 1099511627776 = (1335144790445 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS004G033082F02LogArgument / pow2z q11EdgeS004G033082F02LogK)) = q11EdgeS004G033082F02LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G033082F02LogUp_exact : rup (q11EdgeS004G033082F02LogArgument / pow2z q11EdgeS004G033082F02LogK) = q11EdgeS004G033082F02LogUp := by
  have hBridge1 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt2 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt3 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge4 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (4 : Int) = (16 : Rat) := hBridge4
  have hBridge6 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G033082F02LogK = pow2z (4 : Int) := by simp only [q11EdgeS004G033082F02LogK]
  have hBridge8 : pow2z q11EdgeS004G033082F02LogK = N3.frac (16) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G033082F02LogArgument = N3.frac (3265145984652193015402777791225880987955561) (168056022940427598817413414601914025000000) := rfl
  have hInt10 : (168056022940427598817413414601914025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (2688896367046841581078614633630624400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3265145984652193015402777791225880987955561 : Int) * 1 * (2688896367046841581078614633630624400000000 : Int) = (3265145984652193015402777791225880987955561 : Int) * 168056022940427598817413414601914025000000 * (16 : Int) := rfl
  have hBridge15 : (q11EdgeS004G033082F02LogArgument / pow2z q11EdgeS004G033082F02LogK) = N3.frac (3265145984652193015402777791225880987955561) (2688896367046841581078614633630624400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (2688896367046841581078614633630624400000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1335144790446 : Int)-1) * 2688896367046841581078614633630624400000000 < (3265145984652193015402777791225880987955561 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2125949305326637413119831494166067461262335 rfl
  have hInt18 : (3265145984652193015402777791225880987955561 : Int) * 1099511627776 ≤ (1335144790446 : Int) * 2688896367046841581078614633630624400000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 562947061720204167958783139464556938737664 rfl
  have hBridge19 : (rup (q11EdgeS004G033082F02LogArgument / pow2z q11EdgeS004G033082F02LogK)) = N3.frac (1335144790446) 1099511627776 := root129_rup_cert (1335144790446 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G033082F02LogUp = N3.frac (667572395223) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1335144790446 : Int) * 549755813888 = (667572395223 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS004G033082F02LogArgument / pow2z q11EdgeS004G033082F02LogK)) = q11EdgeS004G033082F02LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G033082F02LogY_exact : logCoordinate q11EdgeS004G033082F02LogDown = q11EdgeS004G033082F02LogY := by
  have hBridge1 : q11EdgeS004G033082F02LogDown = N3.frac (1335144790445) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1335144790445 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (235633162669 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS004G033082F02LogDown - (1 : Rat)) = N3.frac (235633162669) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1335144790445 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2434656418221 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS004G033082F02LogDown + (1 : Rat)) = N3.frac (2434656418221) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2434656418221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2434656418221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (235633162669 : Int) * 1099511627776 * (2434656418221 : Int) = (235633162669 : Int) * 1099511627776 * (2434656418221 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G033082F02LogDown - (1 : Rat)) / (q11EdgeS004G033082F02LogDown + (1 : Rat))) = N3.frac (235633162669) (2434656418221) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G033082F02LogDown = ((q11EdgeS004G033082F02LogDown - (1 : Rat)) / (q11EdgeS004G033082F02LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G033082F02LogDown = N3.frac (235633162669) (2434656418221) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G033082F02LogY = N3.frac (235633162669) (2434656418221) := rfl
  have hInt23 : (2434656418221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2434656418221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (235633162669 : Int) * 2434656418221 = (235633162669 : Int) * 2434656418221 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G033082F02LogDown = q11EdgeS004G033082F02LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G033082F02LogH0 : Rat := ((942058408119482074328979218160162376813715339182847437419728925979399127642254550899562231473901227852874422816857193947612964 : Rat) / 939109625025212250724209298475664744514022708572355862919945197601722012552179352215113473933893729404116569714988624553425795)
def q11EdgeS004G033082F02LogH1 : Rat := ((53109229799068666964603115638845573722170538778139954360941875325220192499260540084282323261779239929 : Rat) / 158431279027705025570987519357750818165002694975760203698193691505323608868882464090214837886719449995)
def q11EdgeS004G033082F02LogH2 : Rat := ((5381617070061680524257521630805530105416460814470179837147176914910725249824 : Rat) / 26727944752648717265781926865848330671663437336433829946458430904878423066195)
def q11EdgeS004G033082F02LogH3 : Rat := ((129777309369969906858678703833296251320170135257997 : Rat) / 901820694858768732058089253351322282747644085238879)
def q11EdgeS004G033082F02LogH4 : Rat := ((2433436204028753933543900 : Rat) / 21734356874210599156284417)
def q11EdgeS004G033082F02LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G033082F02LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G033082F02LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G033082F02LogP1 : Rat := ((55522987349395415203561 : Rat) / 5927551874784708860804841)
def q11EdgeS004G033082F02LogP2 : Rat := ((3082802124201123314490995678682785187067080721 : Rat) / 35135871228263716833432048831869699327830289035281)
def q11EdgeS004G033082F02LogP3 : Rat := ((171166383342708283351551771821822271002998046139535363816856233647481 : Rat) / 208269699371288705967131897655961018220754057167016856725650110947104595321)
def q11EdgeS004G033082F02LogP4 : Rat := ((9503668936978958138237973501868067346206066133987754073996970659854476090268659477129879841 : Rat) / 1234529446969130069384318332657798583103917103707222366479431362379145004173110109793881853662748961)
def q11EdgeS004G033082F02LogP5 : Rat := ((527672090160724866175879483108222997000580698967925137072880807889274977351373464313741862640061034770364485313801 : Rat) / 7317737337858796758889942585524660346862514612252123607168404137156275422484514432845040056627743346006103140636274996520201)
def q11EdgeS004G033082F02LogP6 : Rat := ((29297930786622963688297435917732774529775548551801650851994261768106595952606798186784289409230356581928223473134257189954070617377645361 : Rat) / 43376267676206975205603431614958939266232637513357400224493592848189851066012435345167499894828083211145633896349201738876670001385385098155175093041)
theorem q11EdgeS004G033082F02LogH6_exact : hsum (q11EdgeS004G033082F02LogY ^ 2) 6 0 = q11EdgeS004G033082F02LogH6 := by
  have hBridge1 : q11EdgeS004G033082F02LogY = N3.frac (235633162669) (2434656418221) := rfl
  have hInt2 : (2434656418221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2434656418221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5927551874784708860804841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (235633162669 : Int) * (235633162669 : Int) * (5927551874784708860804841 : Int) = (55522987349395415203561 : Int) * 2434656418221 * 2434656418221 := rfl
  have hBridge6 : (q11EdgeS004G033082F02LogY * q11EdgeS004G033082F02LogY) = N3.frac (55522987349395415203561) (5927551874784708860804841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G033082F02LogY ^ 2) = (q11EdgeS004G033082F02LogY * q11EdgeS004G033082F02LogY) := pow_two q11EdgeS004G033082F02LogY
  have hBridge8 : (q11EdgeS004G033082F02LogY ^ 2) = N3.frac (55522987349395415203561) (5927551874784708860804841) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G033082F02LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G033082F02LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G033082F02LogH5_exact : hsum (q11EdgeS004G033082F02LogY ^ 2) 5 1 = q11EdgeS004G033082F02LogH5 := by
  have hBridge1 : q11EdgeS004G033082F02LogY = N3.frac (235633162669) (2434656418221) := rfl
  have hInt2 : (2434656418221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2434656418221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5927551874784708860804841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (235633162669 : Int) * (235633162669 : Int) * (5927551874784708860804841 : Int) = (55522987349395415203561 : Int) * 2434656418221 * 2434656418221 := rfl
  have hBridge6 : (q11EdgeS004G033082F02LogY * q11EdgeS004G033082F02LogY) = N3.frac (55522987349395415203561) (5927551874784708860804841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G033082F02LogY ^ 2) = (q11EdgeS004G033082F02LogY * q11EdgeS004G033082F02LogY) := pow_two q11EdgeS004G033082F02LogY
  have hBridge8 : (q11EdgeS004G033082F02LogY ^ 2) = N3.frac (55522987349395415203561) (5927551874784708860804841) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G033082F02LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G033082F02LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (5927551874784708860804841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (55522987349395415203561 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 5927551874784708860804841 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G033082F02LogY ^ 2) * q11EdgeS004G033082F02LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G033082F02LogY ^ 2) * q11EdgeS004G033082F02LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G033082F02LogY ^ 2) * q11EdgeS004G033082F02LogH6)) = q11EdgeS004G033082F02LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G033082F02LogY ^ 2) 5 0 q11EdgeS004G033082F02LogH6 q11EdgeS004G033082F02LogH5 q11EdgeS004G033082F02LogH6_exact hBridge32
theorem q11EdgeS004G033082F02LogH4_exact : hsum (q11EdgeS004G033082F02LogY ^ 2) 4 2 = q11EdgeS004G033082F02LogH4 := by
  have hBridge1 : q11EdgeS004G033082F02LogY = N3.frac (235633162669) (2434656418221) := rfl
  have hInt2 : (2434656418221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2434656418221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5927551874784708860804841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (235633162669 : Int) * (235633162669 : Int) * (5927551874784708860804841 : Int) = (55522987349395415203561 : Int) * 2434656418221 * 2434656418221 := rfl
  have hBridge6 : (q11EdgeS004G033082F02LogY * q11EdgeS004G033082F02LogY) = N3.frac (55522987349395415203561) (5927551874784708860804841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G033082F02LogY ^ 2) = (q11EdgeS004G033082F02LogY * q11EdgeS004G033082F02LogY) := pow_two q11EdgeS004G033082F02LogY
  have hBridge8 : (q11EdgeS004G033082F02LogY ^ 2) = N3.frac (55522987349395415203561) (5927551874784708860804841) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G033082F02LogH4 = N3.frac (2433436204028753933543900) (21734356874210599156284417) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G033082F02LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (5927551874784708860804841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (65203070622631797468853251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (55522987349395415203561 : Int) * (1 : Int) * (65203070622631797468853251 : Int) = (55522987349395415203561 : Int) * 5927551874784708860804841 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G033082F02LogY ^ 2) * q11EdgeS004G033082F02LogH5) = N3.frac (55522987349395415203561) (65203070622631797468853251) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (65203070622631797468853251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (21734356874210599156284417 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 65203070622631797468853251 + (55522987349395415203561 : Int) * 9) * (21734356874210599156284417 : Int) = (2433436204028753933543900 : Int) * 9 * 65203070622631797468853251 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G033082F02LogY ^ 2) * q11EdgeS004G033082F02LogH5)) = N3.frac (2433436204028753933543900) (21734356874210599156284417) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (21734356874210599156284417 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (21734356874210599156284417 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2433436204028753933543900 : Int) * 21734356874210599156284417 = (2433436204028753933543900 : Int) * 21734356874210599156284417 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G033082F02LogY ^ 2) * q11EdgeS004G033082F02LogH5)) = q11EdgeS004G033082F02LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G033082F02LogY ^ 2) 4 1 q11EdgeS004G033082F02LogH5 q11EdgeS004G033082F02LogH4 q11EdgeS004G033082F02LogH5_exact hBridge32
theorem q11EdgeS004G033082F02LogH3_exact : hsum (q11EdgeS004G033082F02LogY ^ 2) 3 3 = q11EdgeS004G033082F02LogH3 := by
  have hBridge1 : q11EdgeS004G033082F02LogY = N3.frac (235633162669) (2434656418221) := rfl
  have hInt2 : (2434656418221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2434656418221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5927551874784708860804841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (235633162669 : Int) * (235633162669 : Int) * (5927551874784708860804841 : Int) = (55522987349395415203561 : Int) * 2434656418221 * 2434656418221 := rfl
  have hBridge6 : (q11EdgeS004G033082F02LogY * q11EdgeS004G033082F02LogY) = N3.frac (55522987349395415203561) (5927551874784708860804841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G033082F02LogY ^ 2) = (q11EdgeS004G033082F02LogY * q11EdgeS004G033082F02LogY) := pow_two q11EdgeS004G033082F02LogY
  have hBridge8 : (q11EdgeS004G033082F02LogY ^ 2) = N3.frac (55522987349395415203561) (5927551874784708860804841) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G033082F02LogH3 = N3.frac (129777309369969906858678703833296251320170135257997) (901820694858768732058089253351322282747644085238879) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G033082F02LogH4 = N3.frac (2433436204028753933543900) (21734356874210599156284417) := rfl
  have hInt19 : (5927551874784708860804841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (21734356874210599156284417 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (128831527836966961722584179050188897535377726462697 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (55522987349395415203561 : Int) * (2433436204028753933543900 : Int) * (128831527836966961722584179050188897535377726462697 : Int) = (135111647571849305156360683301050540684629827900 : Int) * 5927551874784708860804841 * 21734356874210599156284417 := rfl
  have hBridge23 : ((q11EdgeS004G033082F02LogY ^ 2) * q11EdgeS004G033082F02LogH4) = N3.frac (135111647571849305156360683301050540684629827900) (128831527836966961722584179050188897535377726462697) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (128831527836966961722584179050188897535377726462697 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (901820694858768732058089253351322282747644085238879 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 128831527836966961722584179050188897535377726462697 + (135111647571849305156360683301050540684629827900 : Int) * 7) * (901820694858768732058089253351322282747644085238879 : Int) = (129777309369969906858678703833296251320170135257997 : Int) * 7 * 128831527836966961722584179050188897535377726462697 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G033082F02LogY ^ 2) * q11EdgeS004G033082F02LogH4)) = N3.frac (129777309369969906858678703833296251320170135257997) (901820694858768732058089253351322282747644085238879) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (901820694858768732058089253351322282747644085238879 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (901820694858768732058089253351322282747644085238879 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (129777309369969906858678703833296251320170135257997 : Int) * 901820694858768732058089253351322282747644085238879 = (129777309369969906858678703833296251320170135257997 : Int) * 901820694858768732058089253351322282747644085238879 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G033082F02LogY ^ 2) * q11EdgeS004G033082F02LogH4)) = q11EdgeS004G033082F02LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G033082F02LogY ^ 2) 3 2 q11EdgeS004G033082F02LogH4 q11EdgeS004G033082F02LogH3 q11EdgeS004G033082F02LogH4_exact hBridge32
theorem q11EdgeS004G033082F02LogH2_exact : hsum (q11EdgeS004G033082F02LogY ^ 2) 2 4 = q11EdgeS004G033082F02LogH2 := by
  have hBridge1 : q11EdgeS004G033082F02LogY = N3.frac (235633162669) (2434656418221) := rfl
  have hInt2 : (2434656418221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2434656418221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5927551874784708860804841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (235633162669 : Int) * (235633162669 : Int) * (5927551874784708860804841 : Int) = (55522987349395415203561 : Int) * 2434656418221 * 2434656418221 := rfl
  have hBridge6 : (q11EdgeS004G033082F02LogY * q11EdgeS004G033082F02LogY) = N3.frac (55522987349395415203561) (5927551874784708860804841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G033082F02LogY ^ 2) = (q11EdgeS004G033082F02LogY * q11EdgeS004G033082F02LogY) := pow_two q11EdgeS004G033082F02LogY
  have hBridge8 : (q11EdgeS004G033082F02LogY ^ 2) = N3.frac (55522987349395415203561) (5927551874784708860804841) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G033082F02LogH2 = N3.frac (5381617070061680524257521630805530105416460814470179837147176914910725249824) (26727944752648717265781926865848330671663437336433829946458430904878423066195) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G033082F02LogH3 = N3.frac (129777309369969906858678703833296251320170135257997) (901820694858768732058089253351322282747644085238879) := rfl
  have hInt19 : (5927551874784708860804841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (901820694858768732058089253351322282747644085238879 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (5345588950529743453156385373169666134332687467286765989291686180975684613239 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (55522987349395415203561 : Int) * (129777309369969906858678703833296251320170135257997 : Int) * (5345588950529743453156385373169666134332687467286765989291686180975684613239 : Int) = (7205623906387414220227251527172794216754669436682769571098146787008127317 : Int) * 5927551874784708860804841 * 901820694858768732058089253351322282747644085238879 := rfl
  have hBridge23 : ((q11EdgeS004G033082F02LogY ^ 2) * q11EdgeS004G033082F02LogH3) = N3.frac (7205623906387414220227251527172794216754669436682769571098146787008127317) (5345588950529743453156385373169666134332687467286765989291686180975684613239) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (5345588950529743453156385373169666134332687467286765989291686180975684613239 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (26727944752648717265781926865848330671663437336433829946458430904878423066195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 5345588950529743453156385373169666134332687467286765989291686180975684613239 + (7205623906387414220227251527172794216754669436682769571098146787008127317 : Int) * 5) * (26727944752648717265781926865848330671663437336433829946458430904878423066195 : Int) = (5381617070061680524257521630805530105416460814470179837147176914910725249824 : Int) * 5 * 5345588950529743453156385373169666134332687467286765989291686180975684613239 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G033082F02LogY ^ 2) * q11EdgeS004G033082F02LogH3)) = N3.frac (5381617070061680524257521630805530105416460814470179837147176914910725249824) (26727944752648717265781926865848330671663437336433829946458430904878423066195) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (26727944752648717265781926865848330671663437336433829946458430904878423066195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (26727944752648717265781926865848330671663437336433829946458430904878423066195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (5381617070061680524257521630805530105416460814470179837147176914910725249824 : Int) * 26727944752648717265781926865848330671663437336433829946458430904878423066195 = (5381617070061680524257521630805530105416460814470179837147176914910725249824 : Int) * 26727944752648717265781926865848330671663437336433829946458430904878423066195 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G033082F02LogY ^ 2) * q11EdgeS004G033082F02LogH3)) = q11EdgeS004G033082F02LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G033082F02LogY ^ 2) 2 3 q11EdgeS004G033082F02LogH3 q11EdgeS004G033082F02LogH2 q11EdgeS004G033082F02LogH3_exact hBridge32
theorem q11EdgeS004G033082F02LogH1_exact : hsum (q11EdgeS004G033082F02LogY ^ 2) 1 5 = q11EdgeS004G033082F02LogH1 := by
  have hBridge1 : q11EdgeS004G033082F02LogY = N3.frac (235633162669) (2434656418221) := rfl
  have hInt2 : (2434656418221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2434656418221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5927551874784708860804841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (235633162669 : Int) * (235633162669 : Int) * (5927551874784708860804841 : Int) = (55522987349395415203561 : Int) * 2434656418221 * 2434656418221 := rfl
  have hBridge6 : (q11EdgeS004G033082F02LogY * q11EdgeS004G033082F02LogY) = N3.frac (55522987349395415203561) (5927551874784708860804841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G033082F02LogY ^ 2) = (q11EdgeS004G033082F02LogY * q11EdgeS004G033082F02LogY) := pow_two q11EdgeS004G033082F02LogY
  have hBridge8 : (q11EdgeS004G033082F02LogY ^ 2) = N3.frac (55522987349395415203561) (5927551874784708860804841) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G033082F02LogH1 = N3.frac (53109229799068666964603115638845573722170538778139954360941875325220192499260540084282323261779239929) (158431279027705025570987519357750818165002694975760203698193691505323608868882464090214837886719449995) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G033082F02LogH2 = N3.frac (5381617070061680524257521630805530105416460814470179837147176914910725249824) (26727944752648717265781926865848330671663437336433829946458430904878423066195) := rfl
  have hInt19 : (5927551874784708860804841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (26727944752648717265781926865848330671663437336433829946458430904878423066195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (158431279027705025570987519357750818165002694975760203698193691505323608868882464090214837886719449995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (55522987349395415203561 : Int) * (5381617070061680524257521630805530105416460814470179837147176914910725249824 : Int) * (158431279027705025570987519357750818165002694975760203698193691505323608868882464090214837886719449995 : Int) = (298803456500325107607275852928634333836307119553219794877311490112322876299718720877377299539423264 : Int) * 5927551874784708860804841 * 26727944752648717265781926865848330671663437336433829946458430904878423066195 := rfl
  have hBridge23 : ((q11EdgeS004G033082F02LogY ^ 2) * q11EdgeS004G033082F02LogH2) = N3.frac (298803456500325107607275852928634333836307119553219794877311490112322876299718720877377299539423264) (158431279027705025570987519357750818165002694975760203698193691505323608868882464090214837886719449995) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (158431279027705025570987519357750818165002694975760203698193691505323608868882464090214837886719449995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (158431279027705025570987519357750818165002694975760203698193691505323608868882464090214837886719449995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 158431279027705025570987519357750818165002694975760203698193691505323608868882464090214837886719449995 + (298803456500325107607275852928634333836307119553219794877311490112322876299718720877377299539423264 : Int) * 3) * (158431279027705025570987519357750818165002694975760203698193691505323608868882464090214837886719449995 : Int) = (53109229799068666964603115638845573722170538778139954360941875325220192499260540084282323261779239929 : Int) * 3 * 158431279027705025570987519357750818165002694975760203698193691505323608868882464090214837886719449995 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G033082F02LogY ^ 2) * q11EdgeS004G033082F02LogH2)) = N3.frac (53109229799068666964603115638845573722170538778139954360941875325220192499260540084282323261779239929) (158431279027705025570987519357750818165002694975760203698193691505323608868882464090214837886719449995) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (158431279027705025570987519357750818165002694975760203698193691505323608868882464090214837886719449995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (158431279027705025570987519357750818165002694975760203698193691505323608868882464090214837886719449995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (53109229799068666964603115638845573722170538778139954360941875325220192499260540084282323261779239929 : Int) * 158431279027705025570987519357750818165002694975760203698193691505323608868882464090214837886719449995 = (53109229799068666964603115638845573722170538778139954360941875325220192499260540084282323261779239929 : Int) * 158431279027705025570987519357750818165002694975760203698193691505323608868882464090214837886719449995 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G033082F02LogY ^ 2) * q11EdgeS004G033082F02LogH2)) = q11EdgeS004G033082F02LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G033082F02LogY ^ 2) 1 4 q11EdgeS004G033082F02LogH2 q11EdgeS004G033082F02LogH1 q11EdgeS004G033082F02LogH2_exact hBridge32
theorem q11EdgeS004G033082F02LogH0_exact : hsum (q11EdgeS004G033082F02LogY ^ 2) 0 6 = q11EdgeS004G033082F02LogH0 := by
  have hBridge1 : q11EdgeS004G033082F02LogY = N3.frac (235633162669) (2434656418221) := rfl
  have hInt2 : (2434656418221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2434656418221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5927551874784708860804841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (235633162669 : Int) * (235633162669 : Int) * (5927551874784708860804841 : Int) = (55522987349395415203561 : Int) * 2434656418221 * 2434656418221 := rfl
  have hBridge6 : (q11EdgeS004G033082F02LogY * q11EdgeS004G033082F02LogY) = N3.frac (55522987349395415203561) (5927551874784708860804841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G033082F02LogY ^ 2) = (q11EdgeS004G033082F02LogY * q11EdgeS004G033082F02LogY) := pow_two q11EdgeS004G033082F02LogY
  have hBridge8 : (q11EdgeS004G033082F02LogY ^ 2) = N3.frac (55522987349395415203561) (5927551874784708860804841) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G033082F02LogH0 = N3.frac (942058408119482074328979218160162376813715339182847437419728925979399127642254550899562231473901227852874422816857193947612964) (939109625025212250724209298475664744514022708572355862919945197601722012552179352215113473933893729404116569714988624553425795) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G033082F02LogH1 = N3.frac (53109229799068666964603115638845573722170538778139954360941875325220192499260540084282323261779239929) (158431279027705025570987519357750818165002694975760203698193691505323608868882464090214837886719449995) := rfl
  have hInt19 : (5927551874784708860804841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (158431279027705025570987519357750818165002694975760203698193691505323608868882464090214837886719449995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (939109625025212250724209298475664744514022708572355862919945197601722012552179352215113473933893729404116569714988624553425795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (55522987349395415203561 : Int) * (53109229799068666964603115638845573722170538778139954360941875325220192499260540084282323261779239929 : Int) * (939109625025212250724209298475664744514022708572355862919945197601722012552179352215113473933893729404116569714988624553425795 : Int) = (2948783094269823604769919684497632299692630610491574499783728377677115090075198684448757540007498448757853101868569394187169 : Int) * 5927551874784708860804841 * 158431279027705025570987519357750818165002694975760203698193691505323608868882464090214837886719449995 := rfl
  have hBridge23 : ((q11EdgeS004G033082F02LogY ^ 2) * q11EdgeS004G033082F02LogH1) = N3.frac (2948783094269823604769919684497632299692630610491574499783728377677115090075198684448757540007498448757853101868569394187169) (939109625025212250724209298475664744514022708572355862919945197601722012552179352215113473933893729404116569714988624553425795) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (939109625025212250724209298475664744514022708572355862919945197601722012552179352215113473933893729404116569714988624553425795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (939109625025212250724209298475664744514022708572355862919945197601722012552179352215113473933893729404116569714988624553425795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 939109625025212250724209298475664744514022708572355862919945197601722012552179352215113473933893729404116569714988624553425795 + (2948783094269823604769919684497632299692630610491574499783728377677115090075198684448757540007498448757853101868569394187169 : Int) * 1) * (939109625025212250724209298475664744514022708572355862919945197601722012552179352215113473933893729404116569714988624553425795 : Int) = (942058408119482074328979218160162376813715339182847437419728925979399127642254550899562231473901227852874422816857193947612964 : Int) * 1 * 939109625025212250724209298475664744514022708572355862919945197601722012552179352215113473933893729404116569714988624553425795 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G033082F02LogY ^ 2) * q11EdgeS004G033082F02LogH1)) = N3.frac (942058408119482074328979218160162376813715339182847437419728925979399127642254550899562231473901227852874422816857193947612964) (939109625025212250724209298475664744514022708572355862919945197601722012552179352215113473933893729404116569714988624553425795) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (939109625025212250724209298475664744514022708572355862919945197601722012552179352215113473933893729404116569714988624553425795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (939109625025212250724209298475664744514022708572355862919945197601722012552179352215113473933893729404116569714988624553425795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (942058408119482074328979218160162376813715339182847437419728925979399127642254550899562231473901227852874422816857193947612964 : Int) * 939109625025212250724209298475664744514022708572355862919945197601722012552179352215113473933893729404116569714988624553425795 = (942058408119482074328979218160162376813715339182847437419728925979399127642254550899562231473901227852874422816857193947612964 : Int) * 939109625025212250724209298475664744514022708572355862919945197601722012552179352215113473933893729404116569714988624553425795 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G033082F02LogY ^ 2) * q11EdgeS004G033082F02LogH1)) = q11EdgeS004G033082F02LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G033082F02LogY ^ 2) 0 5 q11EdgeS004G033082F02LogH1 q11EdgeS004G033082F02LogH0 q11EdgeS004G033082F02LogH1_exact hBridge32
theorem q11EdgeS004G033082F02LogP0_exact : (q11EdgeS004G033082F02LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G033082F02LogP0 := by
  have hBridge1 : q11EdgeS004G033082F02LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G033082F02LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G033082F02LogP1_exact : (q11EdgeS004G033082F02LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G033082F02LogP1 := by
  have hBridge1 : q11EdgeS004G033082F02LogP1 = N3.frac (55522987349395415203561) (5927551874784708860804841) := rfl
  have hBridge2 : q11EdgeS004G033082F02LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G033082F02LogY = N3.frac (235633162669) (2434656418221) := rfl
  have hInt4 : (2434656418221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2434656418221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5927551874784708860804841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (235633162669 : Int) * (235633162669 : Int) * (5927551874784708860804841 : Int) = (55522987349395415203561 : Int) * 2434656418221 * 2434656418221 := rfl
  have hBridge8 : (q11EdgeS004G033082F02LogY * q11EdgeS004G033082F02LogY) = N3.frac (55522987349395415203561) (5927551874784708860804841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G033082F02LogY ^ 2) = (q11EdgeS004G033082F02LogY * q11EdgeS004G033082F02LogY) := pow_two q11EdgeS004G033082F02LogY
  have hBridge10 : (q11EdgeS004G033082F02LogY ^ 2) = N3.frac (55522987349395415203561) (5927551874784708860804841) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5927551874784708860804841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5927551874784708860804841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (55522987349395415203561 : Int) * (5927551874784708860804841 : Int) = (55522987349395415203561 : Int) * 1 * 5927551874784708860804841 := rfl
  have hBridge15 : (q11EdgeS004G033082F02LogP0 * (q11EdgeS004G033082F02LogY ^ 2)) = N3.frac (55522987349395415203561) (5927551874784708860804841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5927551874784708860804841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5927551874784708860804841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (55522987349395415203561 : Int) * 5927551874784708860804841 = (55522987349395415203561 : Int) * 5927551874784708860804841 := rfl
  have hBridge19 : (q11EdgeS004G033082F02LogP0 * (q11EdgeS004G033082F02LogY ^ 2)) = q11EdgeS004G033082F02LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G033082F02LogY ^ 2) 0 q11EdgeS004G033082F02LogP0 q11EdgeS004G033082F02LogP1 q11EdgeS004G033082F02LogP0_exact hBridge19
theorem q11EdgeS004G033082F02LogP2_exact : (q11EdgeS004G033082F02LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G033082F02LogP2 := by
  have hBridge1 : q11EdgeS004G033082F02LogP2 = N3.frac (3082802124201123314490995678682785187067080721) (35135871228263716833432048831869699327830289035281) := rfl
  have hBridge2 : q11EdgeS004G033082F02LogP1 = N3.frac (55522987349395415203561) (5927551874784708860804841) := rfl
  have hBridge3 : q11EdgeS004G033082F02LogY = N3.frac (235633162669) (2434656418221) := rfl
  have hInt4 : (2434656418221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2434656418221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5927551874784708860804841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (235633162669 : Int) * (235633162669 : Int) * (5927551874784708860804841 : Int) = (55522987349395415203561 : Int) * 2434656418221 * 2434656418221 := rfl
  have hBridge8 : (q11EdgeS004G033082F02LogY * q11EdgeS004G033082F02LogY) = N3.frac (55522987349395415203561) (5927551874784708860804841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G033082F02LogY ^ 2) = (q11EdgeS004G033082F02LogY * q11EdgeS004G033082F02LogY) := pow_two q11EdgeS004G033082F02LogY
  have hBridge10 : (q11EdgeS004G033082F02LogY ^ 2) = N3.frac (55522987349395415203561) (5927551874784708860804841) := hBridge9.trans hBridge8
  have hInt11 : (5927551874784708860804841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5927551874784708860804841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (35135871228263716833432048831869699327830289035281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (55522987349395415203561 : Int) * (55522987349395415203561 : Int) * (35135871228263716833432048831869699327830289035281 : Int) = (3082802124201123314490995678682785187067080721 : Int) * 5927551874784708860804841 * 5927551874784708860804841 := rfl
  have hBridge15 : (q11EdgeS004G033082F02LogP1 * (q11EdgeS004G033082F02LogY ^ 2)) = N3.frac (3082802124201123314490995678682785187067080721) (35135871228263716833432048831869699327830289035281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (35135871228263716833432048831869699327830289035281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (35135871228263716833432048831869699327830289035281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3082802124201123314490995678682785187067080721 : Int) * 35135871228263716833432048831869699327830289035281 = (3082802124201123314490995678682785187067080721 : Int) * 35135871228263716833432048831869699327830289035281 := rfl
  have hBridge19 : (q11EdgeS004G033082F02LogP1 * (q11EdgeS004G033082F02LogY ^ 2)) = q11EdgeS004G033082F02LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G033082F02LogY ^ 2) 1 q11EdgeS004G033082F02LogP1 q11EdgeS004G033082F02LogP2 q11EdgeS004G033082F02LogP1_exact hBridge19
theorem q11EdgeS004G033082F02LogP3_exact : (q11EdgeS004G033082F02LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G033082F02LogP3 := by
  have hBridge1 : q11EdgeS004G033082F02LogP3 = N3.frac (171166383342708283351551771821822271002998046139535363816856233647481) (208269699371288705967131897655961018220754057167016856725650110947104595321) := rfl
  have hBridge2 : q11EdgeS004G033082F02LogP2 = N3.frac (3082802124201123314490995678682785187067080721) (35135871228263716833432048831869699327830289035281) := rfl
  have hBridge3 : q11EdgeS004G033082F02LogY = N3.frac (235633162669) (2434656418221) := rfl
  have hInt4 : (2434656418221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2434656418221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5927551874784708860804841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (235633162669 : Int) * (235633162669 : Int) * (5927551874784708860804841 : Int) = (55522987349395415203561 : Int) * 2434656418221 * 2434656418221 := rfl
  have hBridge8 : (q11EdgeS004G033082F02LogY * q11EdgeS004G033082F02LogY) = N3.frac (55522987349395415203561) (5927551874784708860804841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G033082F02LogY ^ 2) = (q11EdgeS004G033082F02LogY * q11EdgeS004G033082F02LogY) := pow_two q11EdgeS004G033082F02LogY
  have hBridge10 : (q11EdgeS004G033082F02LogY ^ 2) = N3.frac (55522987349395415203561) (5927551874784708860804841) := hBridge9.trans hBridge8
  have hInt11 : (35135871228263716833432048831869699327830289035281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5927551874784708860804841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (208269699371288705967131897655961018220754057167016856725650110947104595321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3082802124201123314490995678682785187067080721 : Int) * (55522987349395415203561 : Int) * (208269699371288705967131897655961018220754057167016856725650110947104595321 : Int) = (171166383342708283351551771821822271002998046139535363816856233647481 : Int) * 35135871228263716833432048831869699327830289035281 * 5927551874784708860804841 := rfl
  have hBridge15 : (q11EdgeS004G033082F02LogP2 * (q11EdgeS004G033082F02LogY ^ 2)) = N3.frac (171166383342708283351551771821822271002998046139535363816856233647481) (208269699371288705967131897655961018220754057167016856725650110947104595321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (208269699371288705967131897655961018220754057167016856725650110947104595321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (208269699371288705967131897655961018220754057167016856725650110947104595321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (171166383342708283351551771821822271002998046139535363816856233647481 : Int) * 208269699371288705967131897655961018220754057167016856725650110947104595321 = (171166383342708283351551771821822271002998046139535363816856233647481 : Int) * 208269699371288705967131897655961018220754057167016856725650110947104595321 := rfl
  have hBridge19 : (q11EdgeS004G033082F02LogP2 * (q11EdgeS004G033082F02LogY ^ 2)) = q11EdgeS004G033082F02LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G033082F02LogY ^ 2) 2 q11EdgeS004G033082F02LogP2 q11EdgeS004G033082F02LogP3 q11EdgeS004G033082F02LogP2_exact hBridge19
theorem q11EdgeS004G033082F02LogP4_exact : (q11EdgeS004G033082F02LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G033082F02LogP4 := by
  have hBridge1 : q11EdgeS004G033082F02LogP4 = N3.frac (9503668936978958138237973501868067346206066133987754073996970659854476090268659477129879841) (1234529446969130069384318332657798583103917103707222366479431362379145004173110109793881853662748961) := rfl
  have hBridge2 : q11EdgeS004G033082F02LogP3 = N3.frac (171166383342708283351551771821822271002998046139535363816856233647481) (208269699371288705967131897655961018220754057167016856725650110947104595321) := rfl
  have hBridge3 : q11EdgeS004G033082F02LogY = N3.frac (235633162669) (2434656418221) := rfl
  have hInt4 : (2434656418221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2434656418221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5927551874784708860804841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (235633162669 : Int) * (235633162669 : Int) * (5927551874784708860804841 : Int) = (55522987349395415203561 : Int) * 2434656418221 * 2434656418221 := rfl
  have hBridge8 : (q11EdgeS004G033082F02LogY * q11EdgeS004G033082F02LogY) = N3.frac (55522987349395415203561) (5927551874784708860804841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G033082F02LogY ^ 2) = (q11EdgeS004G033082F02LogY * q11EdgeS004G033082F02LogY) := pow_two q11EdgeS004G033082F02LogY
  have hBridge10 : (q11EdgeS004G033082F02LogY ^ 2) = N3.frac (55522987349395415203561) (5927551874784708860804841) := hBridge9.trans hBridge8
  have hInt11 : (208269699371288705967131897655961018220754057167016856725650110947104595321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5927551874784708860804841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1234529446969130069384318332657798583103917103707222366479431362379145004173110109793881853662748961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (171166383342708283351551771821822271002998046139535363816856233647481 : Int) * (55522987349395415203561 : Int) * (1234529446969130069384318332657798583103917103707222366479431362379145004173110109793881853662748961 : Int) = (9503668936978958138237973501868067346206066133987754073996970659854476090268659477129879841 : Int) * 208269699371288705967131897655961018220754057167016856725650110947104595321 * 5927551874784708860804841 := rfl
  have hBridge15 : (q11EdgeS004G033082F02LogP3 * (q11EdgeS004G033082F02LogY ^ 2)) = N3.frac (9503668936978958138237973501868067346206066133987754073996970659854476090268659477129879841) (1234529446969130069384318332657798583103917103707222366479431362379145004173110109793881853662748961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1234529446969130069384318332657798583103917103707222366479431362379145004173110109793881853662748961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1234529446969130069384318332657798583103917103707222366479431362379145004173110109793881853662748961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (9503668936978958138237973501868067346206066133987754073996970659854476090268659477129879841 : Int) * 1234529446969130069384318332657798583103917103707222366479431362379145004173110109793881853662748961 = (9503668936978958138237973501868067346206066133987754073996970659854476090268659477129879841 : Int) * 1234529446969130069384318332657798583103917103707222366479431362379145004173110109793881853662748961 := rfl
  have hBridge19 : (q11EdgeS004G033082F02LogP3 * (q11EdgeS004G033082F02LogY ^ 2)) = q11EdgeS004G033082F02LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G033082F02LogY ^ 2) 3 q11EdgeS004G033082F02LogP3 q11EdgeS004G033082F02LogP4 q11EdgeS004G033082F02LogP3_exact hBridge19
theorem q11EdgeS004G033082F02LogP5_exact : (q11EdgeS004G033082F02LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G033082F02LogP5 := by
  have hBridge1 : q11EdgeS004G033082F02LogP5 = N3.frac (527672090160724866175879483108222997000580698967925137072880807889274977351373464313741862640061034770364485313801) (7317737337858796758889942585524660346862514612252123607168404137156275422484514432845040056627743346006103140636274996520201) := rfl
  have hBridge2 : q11EdgeS004G033082F02LogP4 = N3.frac (9503668936978958138237973501868067346206066133987754073996970659854476090268659477129879841) (1234529446969130069384318332657798583103917103707222366479431362379145004173110109793881853662748961) := rfl
  have hBridge3 : q11EdgeS004G033082F02LogY = N3.frac (235633162669) (2434656418221) := rfl
  have hInt4 : (2434656418221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2434656418221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5927551874784708860804841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (235633162669 : Int) * (235633162669 : Int) * (5927551874784708860804841 : Int) = (55522987349395415203561 : Int) * 2434656418221 * 2434656418221 := rfl
  have hBridge8 : (q11EdgeS004G033082F02LogY * q11EdgeS004G033082F02LogY) = N3.frac (55522987349395415203561) (5927551874784708860804841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G033082F02LogY ^ 2) = (q11EdgeS004G033082F02LogY * q11EdgeS004G033082F02LogY) := pow_two q11EdgeS004G033082F02LogY
  have hBridge10 : (q11EdgeS004G033082F02LogY ^ 2) = N3.frac (55522987349395415203561) (5927551874784708860804841) := hBridge9.trans hBridge8
  have hInt11 : (1234529446969130069384318332657798583103917103707222366479431362379145004173110109793881853662748961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5927551874784708860804841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (7317737337858796758889942585524660346862514612252123607168404137156275422484514432845040056627743346006103140636274996520201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9503668936978958138237973501868067346206066133987754073996970659854476090268659477129879841 : Int) * (55522987349395415203561 : Int) * (7317737337858796758889942585524660346862514612252123607168404137156275422484514432845040056627743346006103140636274996520201 : Int) = (527672090160724866175879483108222997000580698967925137072880807889274977351373464313741862640061034770364485313801 : Int) * 1234529446969130069384318332657798583103917103707222366479431362379145004173110109793881853662748961 * 5927551874784708860804841 := rfl
  have hBridge15 : (q11EdgeS004G033082F02LogP4 * (q11EdgeS004G033082F02LogY ^ 2)) = N3.frac (527672090160724866175879483108222997000580698967925137072880807889274977351373464313741862640061034770364485313801) (7317737337858796758889942585524660346862514612252123607168404137156275422484514432845040056627743346006103140636274996520201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (7317737337858796758889942585524660346862514612252123607168404137156275422484514432845040056627743346006103140636274996520201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (7317737337858796758889942585524660346862514612252123607168404137156275422484514432845040056627743346006103140636274996520201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (527672090160724866175879483108222997000580698967925137072880807889274977351373464313741862640061034770364485313801 : Int) * 7317737337858796758889942585524660346862514612252123607168404137156275422484514432845040056627743346006103140636274996520201 = (527672090160724866175879483108222997000580698967925137072880807889274977351373464313741862640061034770364485313801 : Int) * 7317737337858796758889942585524660346862514612252123607168404137156275422484514432845040056627743346006103140636274996520201 := rfl
  have hBridge19 : (q11EdgeS004G033082F02LogP4 * (q11EdgeS004G033082F02LogY ^ 2)) = q11EdgeS004G033082F02LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G033082F02LogY ^ 2) 4 q11EdgeS004G033082F02LogP4 q11EdgeS004G033082F02LogP5 q11EdgeS004G033082F02LogP4_exact hBridge19
theorem q11EdgeS004G033082F02LogP6_exact : (q11EdgeS004G033082F02LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G033082F02LogP6 := by
  have hBridge1 : q11EdgeS004G033082F02LogP6 = N3.frac (29297930786622963688297435917732774529775548551801650851994261768106595952606798186784289409230356581928223473134257189954070617377645361) (43376267676206975205603431614958939266232637513357400224493592848189851066012435345167499894828083211145633896349201738876670001385385098155175093041) := rfl
  have hBridge2 : q11EdgeS004G033082F02LogP5 = N3.frac (527672090160724866175879483108222997000580698967925137072880807889274977351373464313741862640061034770364485313801) (7317737337858796758889942585524660346862514612252123607168404137156275422484514432845040056627743346006103140636274996520201) := rfl
  have hBridge3 : q11EdgeS004G033082F02LogY = N3.frac (235633162669) (2434656418221) := rfl
  have hInt4 : (2434656418221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2434656418221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5927551874784708860804841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (235633162669 : Int) * (235633162669 : Int) * (5927551874784708860804841 : Int) = (55522987349395415203561 : Int) * 2434656418221 * 2434656418221 := rfl
  have hBridge8 : (q11EdgeS004G033082F02LogY * q11EdgeS004G033082F02LogY) = N3.frac (55522987349395415203561) (5927551874784708860804841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G033082F02LogY ^ 2) = (q11EdgeS004G033082F02LogY * q11EdgeS004G033082F02LogY) := pow_two q11EdgeS004G033082F02LogY
  have hBridge10 : (q11EdgeS004G033082F02LogY ^ 2) = N3.frac (55522987349395415203561) (5927551874784708860804841) := hBridge9.trans hBridge8
  have hInt11 : (7317737337858796758889942585524660346862514612252123607168404137156275422484514432845040056627743346006103140636274996520201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5927551874784708860804841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (43376267676206975205603431614958939266232637513357400224493592848189851066012435345167499894828083211145633896349201738876670001385385098155175093041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (527672090160724866175879483108222997000580698967925137072880807889274977351373464313741862640061034770364485313801 : Int) * (55522987349395415203561 : Int) * (43376267676206975205603431614958939266232637513357400224493592848189851066012435345167499894828083211145633896349201738876670001385385098155175093041 : Int) = (29297930786622963688297435917732774529775548551801650851994261768106595952606798186784289409230356581928223473134257189954070617377645361 : Int) * 7317737337858796758889942585524660346862514612252123607168404137156275422484514432845040056627743346006103140636274996520201 * 5927551874784708860804841 := rfl
  have hBridge15 : (q11EdgeS004G033082F02LogP5 * (q11EdgeS004G033082F02LogY ^ 2)) = N3.frac (29297930786622963688297435917732774529775548551801650851994261768106595952606798186784289409230356581928223473134257189954070617377645361) (43376267676206975205603431614958939266232637513357400224493592848189851066012435345167499894828083211145633896349201738876670001385385098155175093041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (43376267676206975205603431614958939266232637513357400224493592848189851066012435345167499894828083211145633896349201738876670001385385098155175093041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (43376267676206975205603431614958939266232637513357400224493592848189851066012435345167499894828083211145633896349201738876670001385385098155175093041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (29297930786622963688297435917732774529775548551801650851994261768106595952606798186784289409230356581928223473134257189954070617377645361 : Int) * 43376267676206975205603431614958939266232637513357400224493592848189851066012435345167499894828083211145633896349201738876670001385385098155175093041 = (29297930786622963688297435917732774529775548551801650851994261768106595952606798186784289409230356581928223473134257189954070617377645361 : Int) * 43376267676206975205603431614958939266232637513357400224493592848189851066012435345167499894828083211145633896349201738876670001385385098155175093041 := rfl
  have hBridge19 : (q11EdgeS004G033082F02LogP5 * (q11EdgeS004G033082F02LogY ^ 2)) = q11EdgeS004G033082F02LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G033082F02LogY ^ 2) 5 q11EdgeS004G033082F02LogP5 q11EdgeS004G033082F02LogP6 q11EdgeS004G033082F02LogP5_exact hBridge19
def q11EdgeS004G033082F02LogPositive : QI := ⟨((815497427643 : Rat) / 274877906944), ((1630994855287 : Rat) / 549755813888)⟩
theorem q11EdgeS004G033082F02LogPositive_exact : logPos q11EdgeS004G033082F02LogArgument q11EdgeS004G033082F02LogK = q11EdgeS004G033082F02LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G033082F02LogArgument q11EdgeS004G033082F02LogK q11EdgeS004G033082F02LogDown q11EdgeS004G033082F02LogUp q11EdgeS004G033082F02LogY q11EdgeS004G033082F02LogH0 q11EdgeS004G033082F02LogP6 q11EdgeS004G033082F02LogPositive
    q11EdgeS004G033082F02LogDown_exact q11EdgeS004G033082F02LogUp_exact q11EdgeS004G033082F02LogY_exact q11EdgeS004G033082F02LogH0_exact q11EdgeS004G033082F02LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G033082F02LogDown = N3.frac (1335144790445) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G033082F02LogUp = N3.frac (667572395223) (549755813888) := rfl
  have hBridge6 : q11EdgeS004G033082F02LogY = N3.frac (235633162669) (2434656418221) := rfl
  have hBridge7 : q11EdgeS004G033082F02LogH0 = N3.frac (942058408119482074328979218160162376813715339182847437419728925979399127642254550899562231473901227852874422816857193947612964) (939109625025212250724209298475664744514022708572355862919945197601722012552179352215113473933893729404116569714988624553425795) := rfl
  have hBridge8 : q11EdgeS004G033082F02LogP6 = N3.frac (29297930786622963688297435917732774529775548551801650851994261768106595952606798186784289409230356581928223473134257189954070617377645361) (43376267676206975205603431614958939266232637513357400224493592848189851066012435345167499894828083211145633896349201738876670001385385098155175093041) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1335144790445 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1335144790444 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G033082F02LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (2434656418221 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2434656418220 rfl
  have hInt15 : (0 : Int) * 2434656418221 ≤ (235633162669 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 235633162669 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS004G033082F02LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2434656418221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (939109625025212250724209298475664744514022708572355862919945197601722012552179352215113473933893729404116569714988624553425795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2286409275980749645168493223919105042010517586961028837632463441254618594382020584531640172750970153763078236275051247473002981709809410695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (235633162669 : Int) * (942058408119482074328979218160162376813715339182847437419728925979399127642254550899562231473901227852874422816857193947612964 : Int) * (2286409275980749645168493223919105042010517586961028837632463441254618594382020584531640172750970153763078236275051247473002981709809410695 : Int) = (221980202124117110008389909133453980231199860427932399756132783645188414786604061030022087569778399650695192470833996376800767810465240916 : Int) * 2434656418221 * 939109625025212250724209298475664744514022708572355862919945197601722012552179352215113473933893729404116569714988624553425795 := rfl
  have hBridge21 : (q11EdgeS004G033082F02LogY * q11EdgeS004G033082F02LogH0) = N3.frac (221980202124117110008389909133453980231199860427932399756132783645188414786604061030022087569778399650695192470833996376800767810465240916) (2286409275980749645168493223919105042010517586961028837632463441254618594382020584531640172750970153763078236275051247473002981709809410695) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (2286409275980749645168493223919105042010517586961028837632463441254618594382020584531640172750970153763078236275051247473002981709809410695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2286409275980749645168493223919105042010517586961028837632463441254618594382020584531640172750970153763078236275051247473002981709809410695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (221980202124117110008389909133453980231199860427932399756132783645188414786604061030022087569778399650695192470833996376800767810465240916 : Int) * (2286409275980749645168493223919105042010517586961028837632463441254618594382020584531640172750970153763078236275051247473002981709809410695 : Int) = (443960404248234220016779818266907960462399720855864799512265567290376829573208122060044175139556799301390384941667992753601535620930481832 : Int) * 1 * 2286409275980749645168493223919105042010517586961028837632463441254618594382020584531640172750970153763078236275051247473002981709809410695 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS004G033082F02LogY * q11EdgeS004G033082F02LogH0)) = N3.frac (443960404248234220016779818266907960462399720855864799512265567290376829573208122060044175139556799301390384941667992753601535620930481832) (2286409275980749645168493223919105042010517586961028837632463441254618594382020584531640172750970153763078236275051247473002981709809410695) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2434656418221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (43376267676206975205603431614958939266232637513357400224493592848189851066012435345167499894828083211145633896349201738876670001385385098155175093041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (105606308496349413237131005864622244677911427180800568074809952077337404599781274466510847115239535273410773088088115873826018313632740790931227106878311482700061 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (235633162669 : Int) * (29297930786622963688297435917732774529775548551801650851994261768106595952606798186784289409230356581928223473134257189954070617377645361 : Int) * (105606308496349413237131005864622244677911427180800568074809952077337404599781274466510847115239535273410773088088115873826018313632740790931227106878311482700061 : Int) = (6903564090909431931935469929258730162447301815965385768230706326258829080232454691741796712378750522562367907327228575716930354423259967552706228509 : Int) * 2434656418221 * 43376267676206975205603431614958939266232637513357400224493592848189851066012435345167499894828083211145633896349201738876670001385385098155175093041 := rfl
  have hBridge31 : (q11EdgeS004G033082F02LogY * q11EdgeS004G033082F02LogP6) = N3.frac (6903564090909431931935469929258730162447301815965385768230706326258829080232454691741796712378750522562367907327228575716930354423259967552706228509) (105606308496349413237131005864622244677911427180800568074809952077337404599781274466510847115239535273410773088088115873826018313632740790931227106878311482700061) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2434656418221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2434656418221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (5927551874784708860804841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (235633162669 : Int) * (235633162669 : Int) * (5927551874784708860804841 : Int) = (55522987349395415203561 : Int) * 2434656418221 * 2434656418221 := rfl
  have hBridge36 : (q11EdgeS004G033082F02LogY * q11EdgeS004G033082F02LogY) = N3.frac (55522987349395415203561) (5927551874784708860804841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS004G033082F02LogY ^ 2) = (q11EdgeS004G033082F02LogY * q11EdgeS004G033082F02LogY) := pow_two q11EdgeS004G033082F02LogY
  have hBridge38 : (q11EdgeS004G033082F02LogY ^ 2) = N3.frac (55522987349395415203561) (5927551874784708860804841) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (5927551874784708860804841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (5927551874784708860804841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 5927551874784708860804841 - (55522987349395415203561 : Int) * 1) * (5927551874784708860804841 : Int) = (5872028887435313445601280 : Int) * 1 * 5927551874784708860804841 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS004G033082F02LogY ^ 2)) = N3.frac (5872028887435313445601280) (5927551874784708860804841) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (105606308496349413237131005864622244677911427180800568074809952077337404599781274466510847115239535273410773088088115873826018313632740790931227106878311482700061 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5927551874784708860804841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (104617101171888482122023118786747587235974556763292806450579490192939807524566063996655754974234574018229337962960526006173554305716494525268231980549619455098880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (5872028887435313445601280 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (6903564090909431931935469929258730162447301815965385768230706326258829080232454691741796712378750522562367907327228575716930354423259967552706228509 : Int) * 5927551874784708860804841 * (104617101171888482122023118786747587235974556763292806450579490192939807524566063996655754974234574018229337962960526006173554305716494525268231980549619455098880 : Int) = (6903564090909431931935469929258730162447301815965385768230706326258829080232454691741796712378750522562367907327228575716930354423259967552706228509 : Int) * 105606308496349413237131005864622244677911427180800568074809952077337404599781274466510847115239535273410773088088115873826018313632740790931227106878311482700061 * (5872028887435313445601280 : Int) := rfl
  have hBridge49 : ((q11EdgeS004G033082F02LogY * q11EdgeS004G033082F02LogP6) / ((1 : Rat) - (q11EdgeS004G033082F02LogY ^ 2))) = N3.frac (6903564090909431931935469929258730162447301815965385768230706326258829080232454691741796712378750522562367907327228575716930354423259967552706228509) (104617101171888482122023118786747587235974556763292806450579490192939807524566063996655754974234574018229337962960526006173554305716494525268231980549619455098880) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (104617101171888482122023118786747587235974556763292806450579490192939807524566063996655754974234574018229337962960526006173554305716494525268231980549619455098880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (52308550585944241061011559393373793617987278381646403225289745096469903762283031998327877487117287009114668981480263003086777152858247262634115990274809727549440 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (6903564090909431931935469929258730162447301815965385768230706326258829080232454691741796712378750522562367907327228575716930354423259967552706228509 : Int) * (52308550585944241061011559393373793617987278381646403225289745096469903762283031998327877487117287009114668981480263003086777152858247262634115990274809727549440 : Int) = (6903564090909431931935469929258730162447301815965385768230706326258829080232454691741796712378750522562367907327228575716930354423259967552706228509 : Int) * 1 * 104617101171888482122023118786747587235974556763292806450579490192939807524566063996655754974234574018229337962960526006173554305716494525268231980549619455098880 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS004G033082F02LogY * q11EdgeS004G033082F02LogP6) / ((1 : Rat) - (q11EdgeS004G033082F02LogY ^ 2)))) = N3.frac (6903564090909431931935469929258730162447301815965385768230706326258829080232454691741796712378750522562367907327228575716930354423259967552706228509) (52308550585944241061011559393373793617987278381646403225289745096469903762283031998327877487117287009114668981480263003086777152858247262634115990274809727549440) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hBridge60 : (q11EdgeS004G033082F02LogK : Rat) = (4 : Rat) := by simp only [q11EdgeS004G033082F02LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS004G033082F02LogK : Rat) = N3.frac (4) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (4 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS004G033082F02LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((667572395223 : Int) * 1099511627776 - (1335144790445 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge70 : (q11EdgeS004G033082F02LogUp - q11EdgeS004G033082F02LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1335144790445 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1335144790445 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 1099511627776 * (1335144790445 : Int) = (1 : Int) * 1099511627776 * (1335144790445 : Int) := rfl
  have hBridge76 : ((q11EdgeS004G033082F02LogUp - q11EdgeS004G033082F02LogDown) / q11EdgeS004G033082F02LogDown) = N3.frac (1) (1335144790445) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (2286409275980749645168493223919105042010517586961028837632463441254618594382020584531640172750970153763078236275051247473002981709809410695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (52308550585944241061011559393373793617987278381646403225289745096469903762283031998327877487117287009114668981480263003086777152858247262634115990274809727549440 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (805551679023541312339578014657956421717004087077354609669462074485636517939158692774249313301606219940365902314796050247536368154017007844565386250232069804261376 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((443960404248234220016779818266907960462399720855864799512265567290376829573208122060044175139556799301390384941667992753601535620930481832 : Int) * 52308550585944241061011559393373793617987278381646403225289745096469903762283031998327877487117287009114668981480263003086777152858247262634115990274809727549440 - (6903564090909431931935469929258730162447301815965385768230706326258829080232454691741796712378750522562367907327228575716930354423259967552706228509 : Int) * 2286409275980749645168493223919105042010517586961028837632463441254618594382020584531640172750970153763078236275051247473002981709809410695) * (805551679023541312339578014657956421717004087077354609669462074485636517939158692774249313301606219940365902314796050247536368154017007844565386250232069804261376 : Int) = (156416899117279132630856836924088062101893178021541025553361541885009332574904150071943434136784077624997744082742468581540871824925642619401222264936743005437659 : Int) * 2286409275980749645168493223919105042010517586961028837632463441254618594382020584531640172750970153763078236275051247473002981709809410695 * 52308550585944241061011559393373793617987278381646403225289745096469903762283031998327877487117287009114668981480263003086777152858247262634115990274809727549440 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS004G033082F02LogY * q11EdgeS004G033082F02LogH0)) - ((2 : Rat) * ((q11EdgeS004G033082F02LogY * q11EdgeS004G033082F02LogP6) / ((1 : Rat) - (q11EdgeS004G033082F02LogY ^ 2))))) = N3.frac (156416899117279132630856836924088062101893178021541025553361541885009332574904150071943434136784077624997744082742468581540871824925642619401222264936743005437659) (805551679023541312339578014657956421717004087077354609669462074485636517939158692774249313301606219940365902314796050247536368154017007844565386250232069804261376) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (4 : Int) * (693147180559945309417 : Int) * (250000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS004G033082F02LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (805551679023541312339578014657956421717004087077354609669462074485636517939158692774249313301606219940365902314796050247536368154017007844565386250232069804261376 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (384116973411341339273251540497759066446783107317616753420573270075624712915019365679859787607958898515875769765279793857353385998734001085550969243160281088000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((156416899117279132630856836924088062101893178021541025553361541885009332574904150071943434136784077624997744082742468581540871824925642619401222264936743005437659 : Int) * 250000000000000000000 + (693147180559945309417 : Int) * 805551679023541312339578014657956421717004087077354609669462074485636517939158692774249313301606219940365902314796050247536368154017007844565386250232069804261376) * (384116973411341339273251540497759066446783107317616753420573270075624712915019365679859787607958898515875769765279793857353385998734001085550969243160281088000000000000000000000 : Int) = (1139583778171191180384850732891560412205439387303844524172805199896086573509368397038612045425955074491389270870097946375767182126496003002758331184766770796815210765692060107159 : Int) * 805551679023541312339578014657956421717004087077354609669462074485636517939158692774249313301606219940365902314796050247536368154017007844565386250232069804261376 * 250000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS004G033082F02LogY * q11EdgeS004G033082F02LogH0)) - ((2 : Rat) * ((q11EdgeS004G033082F02LogY * q11EdgeS004G033082F02LogP6) / ((1 : Rat) - (q11EdgeS004G033082F02LogY ^ 2))))) + ((q11EdgeS004G033082F02LogK : Rat) * L2.lo)) = N3.frac (1139583778171191180384850732891560412205439387303844524172805199896086573509368397038612045425955074491389270870097946375767182126496003002758331184766770796815210765692060107159) (384116973411341339273251540497759066446783107317616753420573270075624712915019365679859787607958898515875769765279793857353385998734001085550969243160281088000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (2286409275980749645168493223919105042010517586961028837632463441254618594382020584531640172750970153763078236275051247473002981709809410695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (52308550585944241061011559393373793617987278381646403225289745096469903762283031998327877487117287009114668981480263003086777152858247262634115990274809727549440 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (4027758395117706561697890073289782108585020435386773048347310372428182589695793463871246566508031099701829511573980251237681840770085039222826931251160349021306880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((443960404248234220016779818266907960462399720855864799512265567290376829573208122060044175139556799301390384941667992753601535620930481832 : Int) * 52308550585944241061011559393373793617987278381646403225289745096469903762283031998327877487117287009114668981480263003086777152858247262634115990274809727549440 + (6903564090909431931935469929258730162447301815965385768230706326258829080232454691741796712378750522562367907327228575716930354423259967552706228509 : Int) * 2286409275980749645168493223919105042010517586961028837632463441254618594382020584531640172750970153763078236275051247473002981709809410695) * (4027758395117706561697890073289782108585020435386773048347310372428182589695793463871246566508031099701829511573980251237681840770085039222826931251160349021306880 : Int) = (782084495587458812024284237137958372878571734552722012246466378833354191648764610038072968706448624818695047994186947565432752325288620371587293359686831786378681 : Int) * 2286409275980749645168493223919105042010517586961028837632463441254618594382020584531640172750970153763078236275051247473002981709809410695 * 52308550585944241061011559393373793617987278381646403225289745096469903762283031998327877487117287009114668981480263003086777152858247262634115990274809727549440 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS004G033082F02LogY * q11EdgeS004G033082F02LogH0)) + ((2 : Rat) * ((q11EdgeS004G033082F02LogY * q11EdgeS004G033082F02LogP6) / ((1 : Rat) - (q11EdgeS004G033082F02LogY ^ 2))))) = N3.frac (782084495587458812024284237137958372878571734552722012246466378833354191648764610038072968706448624818695047994186947565432752325288620371587293359686831786378681) (4027758395117706561697890073289782108585020435386773048347310372428182589695793463871246566508031099701829511573980251237681840770085039222826931251160349021306880) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (4027758395117706561697890073289782108585020435386773048347310372428182589695793463871246566508031099701829511573980251237681840770085039222826931251160349021306880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1335144790445 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (805551679023541312339578014657956421717004087077354609669462074485636517939158692774249313301606219940365902314796050247536368154017007844565386250232069804261376 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((782084495587458812024284237137958372878571734552722012246466378833354191648764610038072968706448624818695047994186947565432752325288620371587293359686831786378681 : Int) * 1335144790445 + (1 : Int) * 4027758395117706561697890073289782108585020435386773048347310372428182589695793463871246566508031099701829511573980251237681840770085039222826931251160349021306880) * (805551679023541312339578014657956421717004087077354609669462074485636517939158692774249313301606219940365902314796050247536368154017007844565386250232069804261376 : Int) = (156416899118095106465207824946279661231335272008837069582673706914752665629988444305787476751294442410038977526912725952306203439769770693925775656134162218107173 : Int) * 4027758395117706561697890073289782108585020435386773048347310372428182589695793463871246566508031099701829511573980251237681840770085039222826931251160349021306880 * 1335144790445 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS004G033082F02LogY * q11EdgeS004G033082F02LogH0)) + ((2 : Rat) * ((q11EdgeS004G033082F02LogY * q11EdgeS004G033082F02LogP6) / ((1 : Rat) - (q11EdgeS004G033082F02LogY ^ 2))))) + ((q11EdgeS004G033082F02LogUp - q11EdgeS004G033082F02LogDown) / q11EdgeS004G033082F02LogDown)) = N3.frac (156416899118095106465207824946279661231335272008837069582673706914752665629988444305787476751294442410038977526912725952306203439769770693925775656134162218107173) (805551679023541312339578014657956421717004087077354609669462074485636517939158692774249313301606219940365902314796050247536368154017007844565386250232069804261376) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (125000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (4 : Int) * (693147180559945309418 : Int) * (125000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS004G033082F02LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (125000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (805551679023541312339578014657956421717004087077354609669462074485636517939158692774249313301606219940365902314796050247536368154017007844565386250232069804261376 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (125000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (384116973411341339273251540497759066446783107317616753420573270075624712915019365679859787607958898515875769765279793857353385998734001085550969243160281088000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((156416899118095106465207824946279661231335272008837069582673706914752665629988444305787476751294442410038977526912725952306203439769770693925775656134162218107173 : Int) * 125000000000000000000 + (346573590279972654709 : Int) * 805551679023541312339578014657956421717004087077354609669462074485636517939158692774249313301606219940365902314796050247536368154017007844565386250232069804261376) * (384116973411341339273251540497759066446783107317616753420573270075624712915019365679859787607958898515875769765279793857353385998734001085550969243160281088000000000000000000000 : Int) = (1139583778171580267030727233373302205064898504261474619519341922736420870448151156958630522239398735015823470535823979705982061746143654806497258484177346303048319069239408262761 : Int) * 805551679023541312339578014657956421717004087077354609669462074485636517939158692774249313301606219940365902314796050247536368154017007844565386250232069804261376 * 125000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS004G033082F02LogY * q11EdgeS004G033082F02LogH0)) + ((2 : Rat) * ((q11EdgeS004G033082F02LogY * q11EdgeS004G033082F02LogP6) / ((1 : Rat) - (q11EdgeS004G033082F02LogY ^ 2))))) + ((q11EdgeS004G033082F02LogUp - q11EdgeS004G033082F02LogDown) / q11EdgeS004G033082F02LogDown)) + ((q11EdgeS004G033082F02LogK : Rat) * L2.hi)) = N3.frac (1139583778171580267030727233373302205064898504261474619519341922736420870448151156958630522239398735015823470535823979705982061746143654806497258484177346303048319069239408262761) (384116973411341339273251540497759066446783107317616753420573270075624712915019365679859787607958898515875769765279793857353385998734001085550969243160281088000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (384116973411341339273251540497759066446783107317616753420573270075624712915019365679859787607958898515875769765279793857353385998734001085550969243160281088000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (3261989710572 : Int) * 384116973411341339273251540497759066446783107317616753420573270075624712915019365679859787607958898515875769765279793857353385998734001085550969243160281088000000000000000000000 ≤ (1139583778171191180384850732891560412205439387303844524172805199896086573509368397038612045425955074491389270870097946375767182126496003002758331184766770796815210765692060107159 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 276556335589422042747938143313254176302711908871133005596568657749315927755329401225479660001229946290429724826539132769752041248656566257735576870107683326596343581225080848384 rfl
  have hInt114 : (1139583778171191180384850732891560412205439387303844524172805199896086573509368397038612045425955074491389270870097946375767182126496003002758331184766770796815210765692060107159 : Int) * 1099511627776 < ((3261989710572 : Int)+1) * 384116973411341339273251540497759066446783107317616753420573270075624712915019365679859787607958898515875769765279793857353385998734001085550969243160281088000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 107560637821919296525313397184504890144071198446483747824004612326308785159689964454380127606728952225446044938740661087601344750077434827815392373052597761403656418774919151615 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS004G033082F02LogY * q11EdgeS004G033082F02LogH0)) - ((2 : Rat) * ((q11EdgeS004G033082F02LogY * q11EdgeS004G033082F02LogP6) / ((1 : Rat) - (q11EdgeS004G033082F02LogY ^ 2))))) + ((q11EdgeS004G033082F02LogK : Rat) * L2.lo))) = N3.frac (3261989710572) 1099511627776 := root129_rdn_cert (3261989710572 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (384116973411341339273251540497759066446783107317616753420573270075624712915019365679859787607958898515875769765279793857353385998734001085550969243160281088000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((3261989710574 : Int)-1) * 384116973411341339273251540497759066446783107317616753420573270075624712915019365679859787607958898515875769765279793857353385998734001085550969243160281088000000000000000000000 < (1139583778171580267030727233373302205064898504261474619519341922736420870448151156958630522239398735015823470535823979705982061746143654806497258484177346303048319069239408262761 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 320244653531655826421053437448002394863359759310191186512516362835257398545637044691172535681871743640779938825451753367076041554973003083230207834267547176043029235371434049535 rfl
  have hInt118 : (1139583778171580267030727233373302205064898504261474619519341922736420870448151156958630522239398735015823470535823979705982061746143654806497258484177346303048319069239408262761 : Int) * 1099511627776 ≤ (3261989710574 : Int) * 384116973411341339273251540497759066446783107317616753420573270075624712915019365679859787607958898515875769765279793857353385998734001085550969243160281088000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 63872319879685512852198103049756671583423348007425566908056907240367314369382320988687251926087154875095830939828040490277344443760998002320761408892733911956970764628565950464 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS004G033082F02LogY * q11EdgeS004G033082F02LogH0)) + ((2 : Rat) * ((q11EdgeS004G033082F02LogY * q11EdgeS004G033082F02LogP6) / ((1 : Rat) - (q11EdgeS004G033082F02LogY ^ 2))))) + ((q11EdgeS004G033082F02LogUp - q11EdgeS004G033082F02LogDown) / q11EdgeS004G033082F02LogDown)) + ((q11EdgeS004G033082F02LogK : Rat) * L2.hi))) = N3.frac (3261989710574) 1099511627776 := root129_rup_cert (3261989710574 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS004G033082F02LogPositive.lo = N3.frac (815497427643) (274877906944) := rfl
  have hBridge121 : q11EdgeS004G033082F02LogPositive.hi = N3.frac (1630994855287) (549755813888) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (3261989710572 : Int) * 274877906944 = (815497427643 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS004G033082F02LogY * q11EdgeS004G033082F02LogH0)) - ((2 : Rat) * ((q11EdgeS004G033082F02LogY * q11EdgeS004G033082F02LogP6) / ((1 : Rat) - (q11EdgeS004G033082F02LogY ^ 2))))) + ((q11EdgeS004G033082F02LogK : Rat) * L2.lo))) = q11EdgeS004G033082F02LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (3261989710574 : Int) * 549755813888 = (1630994855287 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS004G033082F02LogY * q11EdgeS004G033082F02LogH0)) + ((2 : Rat) * ((q11EdgeS004G033082F02LogY * q11EdgeS004G033082F02LogP6) / ((1 : Rat) - (q11EdgeS004G033082F02LogY ^ 2))))) + ((q11EdgeS004G033082F02LogUp - q11EdgeS004G033082F02LogDown) / q11EdgeS004G033082F02LogDown)) + ((q11EdgeS004G033082F02LogK : Rat) * L2.hi))) = q11EdgeS004G033082F02LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS004G033082F02LogValue : QI := ⟨((815497427643 : Rat) / 274877906944), ((1630994855287 : Rat) / 549755813888)⟩
theorem q11EdgeS004G033082F02LogValue_exact : logI q11EdgeS004G033082F02LogArgument = q11EdgeS004G033082F02LogValue := by
  refine q11LogI082_exact q11EdgeS004G033082F02LogArgument q11EdgeS004G033082F02LogK q11EdgeS004G033082F02LogPositive q11EdgeS004G033082F02LogValue q11EdgeS004G033082F02LogK_exact q11EdgeS004G033082F02LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G033082F02LogArgument = N3.frac (3265145984652193015402777791225880987955561) (168056022940427598817413414601914025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (168056022940427598817413414601914025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 168056022940427598817413414601914024999999 rfl
  have hInt7 : (0 : Int) * 168056022940427598817413414601914025000000 < (3265145984652193015402777791225880987955561 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3265145984652193015402777791225880987955560 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G033082F02LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G033082F02LogPositive.lo = N3.frac (815497427643) (274877906944) := rfl
  have hBridge10 : q11EdgeS004G033082F02LogPositive.hi = N3.frac (1630994855287) (549755813888) := rfl
  have hBridge11 : q11EdgeS004G033082F02LogValue.lo = N3.frac (815497427643) (274877906944) := rfl
  have hBridge12 : q11EdgeS004G033082F02LogValue.hi = N3.frac (1630994855287) (549755813888) := rfl
  have hInt13 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (815497427643 : Int) * 274877906944 = (815497427643 : Int) * 274877906944 := rfl
  have hBridge16 : q11EdgeS004G033082F02LogPositive.lo = q11EdgeS004G033082F02LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1630994855287 : Int) * 549755813888 = (1630994855287 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS004G033082F02LogPositive.hi = q11EdgeS004G033082F02LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G033082F02AtanMagnitude : Rat := ((1762229470665793689581 : Rat) / 399616412787500000000)
def q11EdgeS004G033082F02AtanReduced : Rat := ((399616412787500000000 : Rat) / 1762229470665793689581)
def q11EdgeS004G033082F02AtanRatio : Rat := ((-163763819515793689581 : Rat) / 7448534295450674758324)
def q11EdgeS004G033082F02AtanDown : Rat := ((-24173913501 : Rat) / 1099511627776)
def q11EdgeS004G033082F02AtanUp : Rat := ((-6043478375 : Rat) / 274877906944)
def q11EdgeS004G033082F02AtanIndex : Nat := 1
theorem q11EdgeS004G033082F02AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G033082F02AtanArgument = q11EdgeS004G033082F02AtanMagnitude := by
  have hBridge1 : q11EdgeS004G033082F02AtanArgument = N3.frac (1762229470665793689581) (399616412787500000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (399616412787500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 399616412787499999999 rfl
  have hInt5 : (0 : Int) * 399616412787500000000 ≤ (1762229470665793689581 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1762229470665793689581 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS004G033082F02AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G033082F02AtanMagnitude = N3.frac (1762229470665793689581) (399616412787500000000) := rfl
  have hInt8 : (399616412787500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (399616412787500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1762229470665793689581 : Int) * 399616412787500000000 = (1762229470665793689581 : Int) * 399616412787500000000 := rfl
  have hBridge11 : q11EdgeS004G033082F02AtanArgument = q11EdgeS004G033082F02AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G033082F02AtanReduced_exact : q11AtanPArg082 q11EdgeS004G033082F02AtanMagnitude = q11EdgeS004G033082F02AtanReduced := by
  have hBridge1 : q11EdgeS004G033082F02AtanMagnitude = N3.frac (1762229470665793689581) (399616412787500000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (399616412787500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 399616412787499999999 rfl
  have hInt5 : (1 : Int) * 399616412787500000000 < (1762229470665793689581 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1362613057878293689580 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS004G033082F02AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (399616412787500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1762229470665793689581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1762229470665793689581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 399616412787500000000 * (1762229470665793689581 : Int) = (399616412787500000000 : Int) * 1 * (1762229470665793689581 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS004G033082F02AtanMagnitude) = N3.frac (399616412787500000000) (1762229470665793689581) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS004G033082F02AtanReduced = N3.frac (399616412787500000000) (1762229470665793689581) := rfl
  have hInt14 : (1762229470665793689581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1762229470665793689581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (399616412787500000000 : Int) * 1762229470665793689581 = (399616412787500000000 : Int) * 1762229470665793689581 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS004G033082F02AtanMagnitude) = q11EdgeS004G033082F02AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS004G033082F02AtanIndex_exact : atIdx q11EdgeS004G033082F02AtanReduced = q11EdgeS004G033082F02AtanIndex := by
  have hBridge1 : q11EdgeS004G033082F02AtanReduced = N3.frac (399616412787500000000) (1762229470665793689581) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (1762229470665793689581 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1762229470665793689580 rfl
  have hInt12 : (1 : Int) * 1762229470665793689581 ≤ (399616412787500000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1434701831634206310419 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS004G033082F02AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (1762229470665793689581 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1762229470665793689580 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (399616412787500000000 : Int) * 8 < (3 : Int) * 1762229470665793689581 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2089757109697381068742 rfl
  have hBridge25 : q11EdgeS004G033082F02AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS004G033082F02AtanIndex]
theorem q11EdgeS004G033082F02AtanRatio_exact : (q11EdgeS004G033082F02AtanReduced - (q11EdgeS004G033082F02AtanIndex : Rat) / 4) / (1 + q11EdgeS004G033082F02AtanReduced * ((q11EdgeS004G033082F02AtanIndex : Rat) / 4)) = q11EdgeS004G033082F02AtanRatio := by
  have hBridge1 : q11EdgeS004G033082F02AtanReduced = N3.frac (399616412787500000000) (1762229470665793689581) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS004G033082F02AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS004G033082F02AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS004G033082F02AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G033082F02AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (1762229470665793689581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7048917882663174758324 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((399616412787500000000 : Int) * 4 - (1 : Int) * 1762229470665793689581) * (7048917882663174758324 : Int) = (-163763819515793689581 : Int) * 1762229470665793689581 * 4 := rfl
  have hBridge16 : (q11EdgeS004G033082F02AtanReduced - ((q11EdgeS004G033082F02AtanIndex : Rat) / (4 : Rat))) = N3.frac (-163763819515793689581) (7048917882663174758324) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (1762229470665793689581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1762229470665793689581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (399616412787500000000 : Int) * (1 : Int) * (1762229470665793689581 : Int) = (99904103196875000000 : Int) * 1762229470665793689581 * 4 := rfl
  have hBridge22 : (q11EdgeS004G033082F02AtanReduced * ((q11EdgeS004G033082F02AtanIndex : Rat) / (4 : Rat))) = N3.frac (99904103196875000000) (1762229470665793689581) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1762229470665793689581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1762229470665793689581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1762229470665793689581 + (99904103196875000000 : Int) * 1) * (1762229470665793689581 : Int) = (1862133573862668689581 : Int) * 1 * 1762229470665793689581 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G033082F02AtanReduced * ((q11EdgeS004G033082F02AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1862133573862668689581) (1762229470665793689581) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (7048917882663174758324 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1762229470665793689581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (7448534295450674758324 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1862133573862668689581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-163763819515793689581 : Int) * 1762229470665793689581 * (7448534295450674758324 : Int) = (-163763819515793689581 : Int) * 7048917882663174758324 * (1862133573862668689581 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G033082F02AtanReduced - ((q11EdgeS004G033082F02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G033082F02AtanReduced * ((q11EdgeS004G033082F02AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-163763819515793689581) (7448534295450674758324) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G033082F02AtanRatio = N3.frac (-163763819515793689581) (7448534295450674758324) := rfl
  have hInt35 : (7448534295450674758324 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (7448534295450674758324 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-163763819515793689581 : Int) * 7448534295450674758324 = (-163763819515793689581 : Int) * 7448534295450674758324 := rfl
  have hBridge38 : ((q11EdgeS004G033082F02AtanReduced - ((q11EdgeS004G033082F02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G033082F02AtanReduced * ((q11EdgeS004G033082F02AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G033082F02AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G033082F02AtanDown_exact : rdn q11EdgeS004G033082F02AtanRatio = q11EdgeS004G033082F02AtanDown := by
  have hBridge1 : q11EdgeS004G033082F02AtanRatio = N3.frac (-163763819515793689581) (7448534295450674758324) := rfl
  have hInt2 : 0 < (7448534295450674758324 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-24173913501 : Int) * 7448534295450674758324 ≤ (-163763819515793689581 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 831193648014294330468 rfl
  have hInt4 : (-163763819515793689581 : Int) * 1099511627776 < ((-24173913501 : Int)+1) * 7448534295450674758324 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6617340647436380427855 rfl
  have hBridge5 : (rdn q11EdgeS004G033082F02AtanRatio) = N3.frac (-24173913501) 1099511627776 := root129_rdn_cert (-24173913501 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G033082F02AtanDown = N3.frac (-24173913501) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-24173913501 : Int) * 1099511627776 = (-24173913501 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G033082F02AtanRatio) = q11EdgeS004G033082F02AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G033082F02AtanUp_exact : rup q11EdgeS004G033082F02AtanRatio = q11EdgeS004G033082F02AtanUp := by
  have hBridge1 : q11EdgeS004G033082F02AtanRatio = N3.frac (-163763819515793689581) (7448534295450674758324) := rfl
  have hInt2 : 0 < (7448534295450674758324 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-24173913500 : Int)-1) * 7448534295450674758324 < (-163763819515793689581 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 831193648014294330467 rfl
  have hInt4 : (-163763819515793689581 : Int) * 1099511627776 ≤ (-24173913500 : Int) * 7448534295450674758324 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6617340647436380427856 rfl
  have hBridge5 : (rup q11EdgeS004G033082F02AtanRatio) = N3.frac (-24173913500) 1099511627776 := root129_rup_cert (-24173913500 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G033082F02AtanUp = N3.frac (-6043478375) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-24173913500 : Int) * 274877906944 = (-6043478375 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G033082F02AtanRatio) = q11EdgeS004G033082F02AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G033082F02AtanH0 : Rat := ((994006060756375110198466611732783545202816928225713926656653156566485935737627887907026439604867462699304232366784514356517 : Rat) / (385 * 2 ^ 400))
def q11EdgeS004G033082F02AtanH1 : Rat := ((822116582097698406330851037074465780469986987439568682211253406794645672345995382672176986943646729 : Rat) / (1155 * 2 ^ 320))
def q11EdgeS004G033082F02AtanH2 : Rat := ((136000267816799647131168731233420114464468767192450056524397967639866182677 : Rat) / (385 * 2 ^ 240))
def q11EdgeS004G033082F02AtanH3 : Rat := ((16070476159791201885623881322113982347901100953015 : Rat) / (77 * 2 ^ 160))
def q11EdgeS004G033082F02AtanH4 : Rat := ((13292924612915336451074927 : Rat) / (99 * 2 ^ 80))
def q11EdgeS004G033082F02AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G033082F02AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G033082F02AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G033082F02AtanP1 : Rat := ((584378093953830077001 : Rat) / (1 * 2 ^ 80))
def q11EdgeS004G033082F02AtanP2 : Rat := ((341497756693111452797566893977733589154001 : Rat) / (1 * 2 ^ 160))
def q11EdgeS004G033082F02AtanP3 : Rat := ((199563808145829288584560916690819346640090620222317872277231001 : Rat) / (1 * 2 ^ 240))
def q11EdgeS004G033082F02AtanP4 : Rat := ((116620717826427548056941519105725669864021477508203501161457123537750821902894308001 : Rat) / (1 * 2 ^ 320))
def q11EdgeS004G033082F02AtanP5 : Rat := ((68150592798935183800474621863427189437452668683668264955823134076266679890168842876167737238358440385001 : Rat) / (1 * 2 ^ 400))
def q11EdgeS004G033082F02AtanP6 : Rat := ((39825713521665360316997994494660483800147447510005373763338894810724888792960912134241903058943134960496436466356771915462001 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS004G033082F02AtanH6_exact : hsum (-q11EdgeS004G033082F02AtanDown ^ 2) 6 0 = q11EdgeS004G033082F02AtanH6 := by
  have hBridge1 : q11EdgeS004G033082F02AtanDown = N3.frac (-24173913501) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-24173913501 : Int) * (-24173913501 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (584378093953830077001 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G033082F02AtanDown * q11EdgeS004G033082F02AtanDown) = N3.frac (584378093953830077001) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G033082F02AtanDown ^ 2) = (q11EdgeS004G033082F02AtanDown * q11EdgeS004G033082F02AtanDown) := pow_two q11EdgeS004G033082F02AtanDown
  have hBridge8 : (q11EdgeS004G033082F02AtanDown ^ 2) = N3.frac (584378093953830077001) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G033082F02AtanDown ^ 2)) = N3.frac (-584378093953830077001) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (584378093953830077001) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G033082F02AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G033082F02AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G033082F02AtanH5_exact : hsum (-q11EdgeS004G033082F02AtanDown ^ 2) 5 1 = q11EdgeS004G033082F02AtanH5 := by
  have hBridge1 : q11EdgeS004G033082F02AtanDown = N3.frac (-24173913501) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-24173913501 : Int) * (-24173913501 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (584378093953830077001 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G033082F02AtanDown * q11EdgeS004G033082F02AtanDown) = N3.frac (584378093953830077001) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G033082F02AtanDown ^ 2) = (q11EdgeS004G033082F02AtanDown * q11EdgeS004G033082F02AtanDown) := pow_two q11EdgeS004G033082F02AtanDown
  have hBridge8 : (q11EdgeS004G033082F02AtanDown ^ 2) = N3.frac (584378093953830077001) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G033082F02AtanDown ^ 2)) = N3.frac (-584378093953830077001) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (584378093953830077001) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G033082F02AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G033082F02AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-584378093953830077001 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G033082F02AtanDown ^ 2)) * q11EdgeS004G033082F02AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G033082F02AtanDown ^ 2)) * q11EdgeS004G033082F02AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G033082F02AtanDown ^ 2)) * q11EdgeS004G033082F02AtanH6)) = q11EdgeS004G033082F02AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G033082F02AtanDown ^ 2) 5 0 q11EdgeS004G033082F02AtanH6 q11EdgeS004G033082F02AtanH5 q11EdgeS004G033082F02AtanH6_exact hBridge33
private theorem root158SharedFracBridge_b08df119760e6f79 : q11EdgeS004G033082F02AtanH4 = N3.frac (13292924612915336451074927) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G033082F02AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G033082F02AtanH4_exact : hsum (-q11EdgeS004G033082F02AtanDown ^ 2) 4 2 = q11EdgeS004G033082F02AtanH4 := by
  have hBridge1 : q11EdgeS004G033082F02AtanDown = N3.frac (-24173913501) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-24173913501 : Int) * (-24173913501 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (584378093953830077001 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G033082F02AtanDown * q11EdgeS004G033082F02AtanDown) = N3.frac (584378093953830077001) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G033082F02AtanDown ^ 2) = (q11EdgeS004G033082F02AtanDown * q11EdgeS004G033082F02AtanDown) := pow_two q11EdgeS004G033082F02AtanDown
  have hBridge8 : (q11EdgeS004G033082F02AtanDown ^ 2) = N3.frac (584378093953830077001) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G033082F02AtanDown ^ 2)) = N3.frac (-584378093953830077001) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (584378093953830077001) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G033082F02AtanH4 = N3.frac (13292924612915336451074927) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_b08df119760e6f79
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G033082F02AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-584378093953830077001 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-584378093953830077001 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G033082F02AtanDown ^ 2)) * q11EdgeS004G033082F02AtanH5) = N3.frac (-584378093953830077001) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-584378093953830077001 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13292924612915336451074927 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G033082F02AtanDown ^ 2)) * q11EdgeS004G033082F02AtanH5)) = N3.frac (13292924612915336451074927) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13292924612915336451074927 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13292924612915336451074927 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G033082F02AtanDown ^ 2)) * q11EdgeS004G033082F02AtanH5)) = q11EdgeS004G033082F02AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G033082F02AtanDown ^ 2) 4 1 q11EdgeS004G033082F02AtanH5 q11EdgeS004G033082F02AtanH4 q11EdgeS004G033082F02AtanH5_exact hBridge33
private theorem root158SharedFracBridge_edaf17f0ab0d15aa : q11EdgeS004G033082F02AtanH3 = N3.frac (16070476159791201885623881322113982347901100953015) (((77 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G033082F02AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G033082F02AtanH3_exact : hsum (-q11EdgeS004G033082F02AtanDown ^ 2) 3 3 = q11EdgeS004G033082F02AtanH3 := by
  have hBridge1 : q11EdgeS004G033082F02AtanDown = N3.frac (-24173913501) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-24173913501 : Int) * (-24173913501 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (584378093953830077001 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G033082F02AtanDown * q11EdgeS004G033082F02AtanDown) = N3.frac (584378093953830077001) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G033082F02AtanDown ^ 2) = (q11EdgeS004G033082F02AtanDown * q11EdgeS004G033082F02AtanDown) := pow_two q11EdgeS004G033082F02AtanDown
  have hBridge8 : (q11EdgeS004G033082F02AtanDown ^ 2) = N3.frac (584378093953830077001) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G033082F02AtanDown ^ 2)) = N3.frac (-584378093953830077001) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (584378093953830077001) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G033082F02AtanH3 = N3.frac (16070476159791201885623881322113982347901100953015) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_edaf17f0ab0d15aa
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G033082F02AtanH4 = N3.frac (13292924612915336451074927) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_b08df119760e6f79
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-584378093953830077001 : Int) * (13292924612915336451074927 : Int) * (((11 * 2 ^ 160 : Nat) : Int) : Int) = (-863121549818602088093119680732981187736717103 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G033082F02AtanDown ^ 2)) * q11EdgeS004G033082F02AtanH4) = N3.frac (-863121549818602088093119680732981187736717103) (((11 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 160 : Nat) : Int) + (-863121549818602088093119680732981187736717103 : Int) * 7) * (((77 * 2 ^ 160 : Nat) : Int) : Int) = (16070476159791201885623881322113982347901100953015 : Int) * 7 * ((11 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G033082F02AtanDown ^ 2)) * q11EdgeS004G033082F02AtanH4)) = N3.frac (16070476159791201885623881322113982347901100953015) (((77 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (16070476159791201885623881322113982347901100953015 : Int) * ((77 * 2 ^ 160 : Nat) : Int) = (16070476159791201885623881322113982347901100953015 : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G033082F02AtanDown ^ 2)) * q11EdgeS004G033082F02AtanH4)) = q11EdgeS004G033082F02AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G033082F02AtanDown ^ 2) 3 2 q11EdgeS004G033082F02AtanH4 q11EdgeS004G033082F02AtanH3 q11EdgeS004G033082F02AtanH4_exact hBridge33
private theorem root158SharedFracBridge_89b86d956bdc0269 : q11EdgeS004G033082F02AtanH2 = N3.frac (136000267816799647131168731233420114464468767192450056524397967639866182677) (((385 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G033082F02AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G033082F02AtanH2_exact : hsum (-q11EdgeS004G033082F02AtanDown ^ 2) 2 4 = q11EdgeS004G033082F02AtanH2 := by
  have hBridge1 : q11EdgeS004G033082F02AtanDown = N3.frac (-24173913501) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-24173913501 : Int) * (-24173913501 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (584378093953830077001 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G033082F02AtanDown * q11EdgeS004G033082F02AtanDown) = N3.frac (584378093953830077001) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G033082F02AtanDown ^ 2) = (q11EdgeS004G033082F02AtanDown * q11EdgeS004G033082F02AtanDown) := pow_two q11EdgeS004G033082F02AtanDown
  have hBridge8 : (q11EdgeS004G033082F02AtanDown ^ 2) = N3.frac (584378093953830077001) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G033082F02AtanDown ^ 2)) = N3.frac (-584378093953830077001) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (584378093953830077001) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G033082F02AtanH2 = N3.frac (136000267816799647131168731233420114464468767192450056524397967639866182677) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_89b86d956bdc0269
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G033082F02AtanH3 = N3.frac (16070476159791201885623881322113982347901100953015) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_edaf17f0ab0d15aa
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-584378093953830077001 : Int) * (16070476159791201885623881322113982347901100953015 : Int) * (((77 * 2 ^ 240 : Nat) : Int) : Int) = (-9391234227189249349035264756922250849498573394520650193141971933108015 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G033082F02AtanDown ^ 2)) * q11EdgeS004G033082F02AtanH3) = N3.frac (-9391234227189249349035264756922250849498573394520650193141971933108015) (((77 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 240 : Nat) : Int) + (-9391234227189249349035264756922250849498573394520650193141971933108015 : Int) * 5) * (((385 * 2 ^ 240 : Nat) : Int) : Int) = (136000267816799647131168731233420114464468767192450056524397967639866182677 : Int) * 5 * ((77 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G033082F02AtanDown ^ 2)) * q11EdgeS004G033082F02AtanH3)) = N3.frac (136000267816799647131168731233420114464468767192450056524397967639866182677) (((385 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (136000267816799647131168731233420114464468767192450056524397967639866182677 : Int) * ((385 * 2 ^ 240 : Nat) : Int) = (136000267816799647131168731233420114464468767192450056524397967639866182677 : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G033082F02AtanDown ^ 2)) * q11EdgeS004G033082F02AtanH3)) = q11EdgeS004G033082F02AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G033082F02AtanDown ^ 2) 2 3 q11EdgeS004G033082F02AtanH3 q11EdgeS004G033082F02AtanH2 q11EdgeS004G033082F02AtanH3_exact hBridge33
private theorem root158SharedFracBridge_d16b75c7f5bac32e : q11EdgeS004G033082F02AtanH1 = N3.frac (822116582097698406330851037074465780469986987439568682211253406794645672345995382672176986943646729) (((1155 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G033082F02AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G033082F02AtanH1_exact : hsum (-q11EdgeS004G033082F02AtanDown ^ 2) 1 5 = q11EdgeS004G033082F02AtanH1 := by
  have hBridge1 : q11EdgeS004G033082F02AtanDown = N3.frac (-24173913501) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-24173913501 : Int) * (-24173913501 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (584378093953830077001 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G033082F02AtanDown * q11EdgeS004G033082F02AtanDown) = N3.frac (584378093953830077001) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G033082F02AtanDown ^ 2) = (q11EdgeS004G033082F02AtanDown * q11EdgeS004G033082F02AtanDown) := pow_two q11EdgeS004G033082F02AtanDown
  have hBridge8 : (q11EdgeS004G033082F02AtanDown ^ 2) = N3.frac (584378093953830077001) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G033082F02AtanDown ^ 2)) = N3.frac (-584378093953830077001) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (584378093953830077001) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G033082F02AtanH1 = N3.frac (822116582097698406330851037074465780469986987439568682211253406794645672345995382672176986943646729) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_d16b75c7f5bac32e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G033082F02AtanH2 = N3.frac (136000267816799647131168731233420114464468767192450056524397967639866182677) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_89b86d956bdc0269
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-584378093953830077001 : Int) * (136000267816799647131168731233420114464468767192450056524397967639866182677 : Int) * (((385 * 2 ^ 320 : Nat) : Int) : Int) = (-79475577283991797077439933603927884018084555914211406119204072302974026517076362221138842311677 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G033082F02AtanDown ^ 2)) * q11EdgeS004G033082F02AtanH2) = N3.frac (-79475577283991797077439933603927884018084555914211406119204072302974026517076362221138842311677) (((385 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 320 : Nat) : Int) + (-79475577283991797077439933603927884018084555914211406119204072302974026517076362221138842311677 : Int) * 3) * (((1155 * 2 ^ 320 : Nat) : Int) : Int) = (822116582097698406330851037074465780469986987439568682211253406794645672345995382672176986943646729 : Int) * 3 * ((385 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G033082F02AtanDown ^ 2)) * q11EdgeS004G033082F02AtanH2)) = N3.frac (822116582097698406330851037074465780469986987439568682211253406794645672345995382672176986943646729) (((1155 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (822116582097698406330851037074465780469986987439568682211253406794645672345995382672176986943646729 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) = (822116582097698406330851037074465780469986987439568682211253406794645672345995382672176986943646729 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G033082F02AtanDown ^ 2)) * q11EdgeS004G033082F02AtanH2)) = q11EdgeS004G033082F02AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G033082F02AtanDown ^ 2) 1 4 q11EdgeS004G033082F02AtanH2 q11EdgeS004G033082F02AtanH1 q11EdgeS004G033082F02AtanH2_exact hBridge33
private theorem root158SharedFracBridge_0637eb5aa153cb37 : q11EdgeS004G033082F02AtanH0 = N3.frac (994006060756375110198466611732783545202816928225713926656653156566485935737627887907026439604867462699304232366784514356517) (((385 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G033082F02AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G033082F02AtanH0_exact : hsum (-q11EdgeS004G033082F02AtanDown ^ 2) 0 6 = q11EdgeS004G033082F02AtanH0 := by
  have hBridge1 : q11EdgeS004G033082F02AtanDown = N3.frac (-24173913501) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-24173913501 : Int) * (-24173913501 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (584378093953830077001 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G033082F02AtanDown * q11EdgeS004G033082F02AtanDown) = N3.frac (584378093953830077001) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G033082F02AtanDown ^ 2) = (q11EdgeS004G033082F02AtanDown * q11EdgeS004G033082F02AtanDown) := pow_two q11EdgeS004G033082F02AtanDown
  have hBridge8 : (q11EdgeS004G033082F02AtanDown ^ 2) = N3.frac (584378093953830077001) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G033082F02AtanDown ^ 2)) = N3.frac (-584378093953830077001) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (584378093953830077001) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G033082F02AtanH0 = N3.frac (994006060756375110198466611732783545202816928225713926656653156566485935737627887907026439604867462699304232366784514356517) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_0637eb5aa153cb37
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G033082F02AtanH1 = N3.frac (822116582097698406330851037074465780469986987439568682211253406794645672345995382672176986943646729) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_d16b75c7f5bac32e
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-584378093953830077001 : Int) * (822116582097698406330851037074465780469986987439568682211253406794645672345995382672176986943646729 : Int) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (-160142307084696819062269488376026414119802013537125783150695701663398738855972025387021407985602403518488842723270593243 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G033082F02AtanDown ^ 2)) * q11EdgeS004G033082F02AtanH1) = N3.frac (-160142307084696819062269488376026414119802013537125783150695701663398738855972025387021407985602403518488842723270593243) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 400 : Nat) : Int) + (-160142307084696819062269488376026414119802013537125783150695701663398738855972025387021407985602403518488842723270593243 : Int) * 1) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (994006060756375110198466611732783545202816928225713926656653156566485935737627887907026439604867462699304232366784514356517 : Int) * 1 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G033082F02AtanDown ^ 2)) * q11EdgeS004G033082F02AtanH1)) = N3.frac (994006060756375110198466611732783545202816928225713926656653156566485935737627887907026439604867462699304232366784514356517) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (994006060756375110198466611732783545202816928225713926656653156566485935737627887907026439604867462699304232366784514356517 : Int) * ((385 * 2 ^ 400 : Nat) : Int) = (994006060756375110198466611732783545202816928225713926656653156566485935737627887907026439604867462699304232366784514356517 : Int) * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G033082F02AtanDown ^ 2)) * q11EdgeS004G033082F02AtanH1)) = q11EdgeS004G033082F02AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G033082F02AtanDown ^ 2) 0 5 q11EdgeS004G033082F02AtanH1 q11EdgeS004G033082F02AtanH0 q11EdgeS004G033082F02AtanH1_exact hBridge33
theorem q11EdgeS004G033082F02AtanP0_exact : (q11EdgeS004G033082F02AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G033082F02AtanP0 := by
  have hBridge1 : q11EdgeS004G033082F02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G033082F02AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_bca68bae9ac11f5f : q11EdgeS004G033082F02AtanP1 = N3.frac (584378093953830077001) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G033082F02AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G033082F02AtanP1_exact : (q11EdgeS004G033082F02AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G033082F02AtanP1 := by
  have hBridge1 : q11EdgeS004G033082F02AtanP1 = N3.frac (584378093953830077001) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_bca68bae9ac11f5f
  have hBridge2 : q11EdgeS004G033082F02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G033082F02AtanDown = N3.frac (-24173913501) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-24173913501 : Int) * (-24173913501 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (584378093953830077001 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G033082F02AtanDown * q11EdgeS004G033082F02AtanDown) = N3.frac (584378093953830077001) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G033082F02AtanDown ^ 2) = (q11EdgeS004G033082F02AtanDown * q11EdgeS004G033082F02AtanDown) := pow_two q11EdgeS004G033082F02AtanDown
  have hBridge10 : (q11EdgeS004G033082F02AtanDown ^ 2) = N3.frac (584378093953830077001) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (584378093953830077001 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (584378093953830077001 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G033082F02AtanP0 * (q11EdgeS004G033082F02AtanDown ^ 2)) = N3.frac (584378093953830077001) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (584378093953830077001 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (584378093953830077001 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G033082F02AtanP0 * (q11EdgeS004G033082F02AtanDown ^ 2)) = q11EdgeS004G033082F02AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G033082F02AtanDown ^ 2) 0 q11EdgeS004G033082F02AtanP0 q11EdgeS004G033082F02AtanP1 q11EdgeS004G033082F02AtanP0_exact hBridge19
private theorem root158SharedFracBridge_b0e308aabb045b9b : q11EdgeS004G033082F02AtanP2 = N3.frac (341497756693111452797566893977733589154001) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G033082F02AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G033082F02AtanP2_exact : (q11EdgeS004G033082F02AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G033082F02AtanP2 := by
  have hBridge1 : q11EdgeS004G033082F02AtanP2 = N3.frac (341497756693111452797566893977733589154001) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_b0e308aabb045b9b
  have hBridge2 : q11EdgeS004G033082F02AtanP1 = N3.frac (584378093953830077001) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_bca68bae9ac11f5f
  have hBridge3 : q11EdgeS004G033082F02AtanDown = N3.frac (-24173913501) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-24173913501 : Int) * (-24173913501 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (584378093953830077001 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G033082F02AtanDown * q11EdgeS004G033082F02AtanDown) = N3.frac (584378093953830077001) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G033082F02AtanDown ^ 2) = (q11EdgeS004G033082F02AtanDown * q11EdgeS004G033082F02AtanDown) := pow_two q11EdgeS004G033082F02AtanDown
  have hBridge10 : (q11EdgeS004G033082F02AtanDown ^ 2) = N3.frac (584378093953830077001) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (584378093953830077001 : Int) * (584378093953830077001 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (341497756693111452797566893977733589154001 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G033082F02AtanP1 * (q11EdgeS004G033082F02AtanDown ^ 2)) = N3.frac (341497756693111452797566893977733589154001) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (341497756693111452797566893977733589154001 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (341497756693111452797566893977733589154001 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G033082F02AtanP1 * (q11EdgeS004G033082F02AtanDown ^ 2)) = q11EdgeS004G033082F02AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G033082F02AtanDown ^ 2) 1 q11EdgeS004G033082F02AtanP1 q11EdgeS004G033082F02AtanP2 q11EdgeS004G033082F02AtanP1_exact hBridge19
private theorem root158SharedFracBridge_2aba67c9176fca75 : q11EdgeS004G033082F02AtanP3 = N3.frac (199563808145829288584560916690819346640090620222317872277231001) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G033082F02AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G033082F02AtanP3_exact : (q11EdgeS004G033082F02AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G033082F02AtanP3 := by
  have hBridge1 : q11EdgeS004G033082F02AtanP3 = N3.frac (199563808145829288584560916690819346640090620222317872277231001) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_2aba67c9176fca75
  have hBridge2 : q11EdgeS004G033082F02AtanP2 = N3.frac (341497756693111452797566893977733589154001) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_b0e308aabb045b9b
  have hBridge3 : q11EdgeS004G033082F02AtanDown = N3.frac (-24173913501) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-24173913501 : Int) * (-24173913501 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (584378093953830077001 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G033082F02AtanDown * q11EdgeS004G033082F02AtanDown) = N3.frac (584378093953830077001) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G033082F02AtanDown ^ 2) = (q11EdgeS004G033082F02AtanDown * q11EdgeS004G033082F02AtanDown) := pow_two q11EdgeS004G033082F02AtanDown
  have hBridge10 : (q11EdgeS004G033082F02AtanDown ^ 2) = N3.frac (584378093953830077001) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (341497756693111452797566893977733589154001 : Int) * (584378093953830077001 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (199563808145829288584560916690819346640090620222317872277231001 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G033082F02AtanP2 * (q11EdgeS004G033082F02AtanDown ^ 2)) = N3.frac (199563808145829288584560916690819346640090620222317872277231001) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (199563808145829288584560916690819346640090620222317872277231001 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (199563808145829288584560916690819346640090620222317872277231001 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G033082F02AtanP2 * (q11EdgeS004G033082F02AtanDown ^ 2)) = q11EdgeS004G033082F02AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G033082F02AtanDown ^ 2) 2 q11EdgeS004G033082F02AtanP2 q11EdgeS004G033082F02AtanP3 q11EdgeS004G033082F02AtanP2_exact hBridge19
private theorem root158SharedFracBridge_6506ff55f3d1c7bd : q11EdgeS004G033082F02AtanP4 = N3.frac (116620717826427548056941519105725669864021477508203501161457123537750821902894308001) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G033082F02AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G033082F02AtanP4_exact : (q11EdgeS004G033082F02AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G033082F02AtanP4 := by
  have hBridge1 : q11EdgeS004G033082F02AtanP4 = N3.frac (116620717826427548056941519105725669864021477508203501161457123537750821902894308001) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_6506ff55f3d1c7bd
  have hBridge2 : q11EdgeS004G033082F02AtanP3 = N3.frac (199563808145829288584560916690819346640090620222317872277231001) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_2aba67c9176fca75
  have hBridge3 : q11EdgeS004G033082F02AtanDown = N3.frac (-24173913501) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-24173913501 : Int) * (-24173913501 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (584378093953830077001 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G033082F02AtanDown * q11EdgeS004G033082F02AtanDown) = N3.frac (584378093953830077001) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G033082F02AtanDown ^ 2) = (q11EdgeS004G033082F02AtanDown * q11EdgeS004G033082F02AtanDown) := pow_two q11EdgeS004G033082F02AtanDown
  have hBridge10 : (q11EdgeS004G033082F02AtanDown ^ 2) = N3.frac (584378093953830077001) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (199563808145829288584560916690819346640090620222317872277231001 : Int) * (584378093953830077001 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (116620717826427548056941519105725669864021477508203501161457123537750821902894308001 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G033082F02AtanP3 * (q11EdgeS004G033082F02AtanDown ^ 2)) = N3.frac (116620717826427548056941519105725669864021477508203501161457123537750821902894308001) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (116620717826427548056941519105725669864021477508203501161457123537750821902894308001 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (116620717826427548056941519105725669864021477508203501161457123537750821902894308001 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G033082F02AtanP3 * (q11EdgeS004G033082F02AtanDown ^ 2)) = q11EdgeS004G033082F02AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G033082F02AtanDown ^ 2) 3 q11EdgeS004G033082F02AtanP3 q11EdgeS004G033082F02AtanP4 q11EdgeS004G033082F02AtanP3_exact hBridge19
private theorem root158SharedFracBridge_2e23bcb98108e62e : q11EdgeS004G033082F02AtanP5 = N3.frac (68150592798935183800474621863427189437452668683668264955823134076266679890168842876167737238358440385001) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G033082F02AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G033082F02AtanP5_exact : (q11EdgeS004G033082F02AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G033082F02AtanP5 := by
  have hBridge1 : q11EdgeS004G033082F02AtanP5 = N3.frac (68150592798935183800474621863427189437452668683668264955823134076266679890168842876167737238358440385001) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_2e23bcb98108e62e
  have hBridge2 : q11EdgeS004G033082F02AtanP4 = N3.frac (116620717826427548056941519105725669864021477508203501161457123537750821902894308001) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_6506ff55f3d1c7bd
  have hBridge3 : q11EdgeS004G033082F02AtanDown = N3.frac (-24173913501) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-24173913501 : Int) * (-24173913501 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (584378093953830077001 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G033082F02AtanDown * q11EdgeS004G033082F02AtanDown) = N3.frac (584378093953830077001) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G033082F02AtanDown ^ 2) = (q11EdgeS004G033082F02AtanDown * q11EdgeS004G033082F02AtanDown) := pow_two q11EdgeS004G033082F02AtanDown
  have hBridge10 : (q11EdgeS004G033082F02AtanDown ^ 2) = N3.frac (584378093953830077001) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (116620717826427548056941519105725669864021477508203501161457123537750821902894308001 : Int) * (584378093953830077001 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (68150592798935183800474621863427189437452668683668264955823134076266679890168842876167737238358440385001 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G033082F02AtanP4 * (q11EdgeS004G033082F02AtanDown ^ 2)) = N3.frac (68150592798935183800474621863427189437452668683668264955823134076266679890168842876167737238358440385001) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (68150592798935183800474621863427189437452668683668264955823134076266679890168842876167737238358440385001 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (68150592798935183800474621863427189437452668683668264955823134076266679890168842876167737238358440385001 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G033082F02AtanP4 * (q11EdgeS004G033082F02AtanDown ^ 2)) = q11EdgeS004G033082F02AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G033082F02AtanDown ^ 2) 4 q11EdgeS004G033082F02AtanP4 q11EdgeS004G033082F02AtanP5 q11EdgeS004G033082F02AtanP4_exact hBridge19
private theorem root158SharedFracBridge_da87ba7e0d4106a4 : q11EdgeS004G033082F02AtanP6 = N3.frac (39825713521665360316997994494660483800147447510005373763338894810724888792960912134241903058943134960496436466356771915462001) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS004G033082F02AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G033082F02AtanP6_exact : (q11EdgeS004G033082F02AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G033082F02AtanP6 := by
  have hBridge1 : q11EdgeS004G033082F02AtanP6 = N3.frac (39825713521665360316997994494660483800147447510005373763338894810724888792960912134241903058943134960496436466356771915462001) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_da87ba7e0d4106a4
  have hBridge2 : q11EdgeS004G033082F02AtanP5 = N3.frac (68150592798935183800474621863427189437452668683668264955823134076266679890168842876167737238358440385001) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_2e23bcb98108e62e
  have hBridge3 : q11EdgeS004G033082F02AtanDown = N3.frac (-24173913501) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-24173913501 : Int) * (-24173913501 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (584378093953830077001 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G033082F02AtanDown * q11EdgeS004G033082F02AtanDown) = N3.frac (584378093953830077001) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G033082F02AtanDown ^ 2) = (q11EdgeS004G033082F02AtanDown * q11EdgeS004G033082F02AtanDown) := pow_two q11EdgeS004G033082F02AtanDown
  have hBridge10 : (q11EdgeS004G033082F02AtanDown ^ 2) = N3.frac (584378093953830077001) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (68150592798935183800474621863427189437452668683668264955823134076266679890168842876167737238358440385001 : Int) * (584378093953830077001 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (39825713521665360316997994494660483800147447510005373763338894810724888792960912134241903058943134960496436466356771915462001 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G033082F02AtanP5 * (q11EdgeS004G033082F02AtanDown ^ 2)) = N3.frac (39825713521665360316997994494660483800147447510005373763338894810724888792960912134241903058943134960496436466356771915462001) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (39825713521665360316997994494660483800147447510005373763338894810724888792960912134241903058943134960496436466356771915462001 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (39825713521665360316997994494660483800147447510005373763338894810724888792960912134241903058943134960496436466356771915462001 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G033082F02AtanP5 * (q11EdgeS004G033082F02AtanDown ^ 2)) = q11EdgeS004G033082F02AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G033082F02AtanDown ^ 2) 5 q11EdgeS004G033082F02AtanP5 q11EdgeS004G033082F02AtanP6 q11EdgeS004G033082F02AtanP5_exact hBridge19
def q11EdgeS004G033082F02AtanSeries : QI := ⟨((-377640880574315074743451284453719367728265590007874205513025282333499165802741986570457321763263155827304615469513327906169436891558751911918251449233731800781 : Rat) / (5005 * 2 ^ 520)), ((-377640880558690723248378430953237448320627039904246086317841468074741423262018901465824775888393585113014274853995874756166933115456567753958140918873440334131 : Rat) / (5005 * 2 ^ 520))⟩
def q11EdgeS004G033082F02AtanShifted : QI := ⟨((365341742071845797083415177671771967124130393581121457474243035016135046804715828677115182700798629074435622212544111313117753112141346244100645171826621174840405164338646211 : Rat) / (477313995361328125 * 2 ^ 520)), ((365341742073335851359827299042987369825615356388112127892755125502277680825973455660553311125230891424056799086421449073820255535868052353379887313578756763384481417428267837 : Rat) / (477313995361328125 * 2 ^ 520))⟩
def q11EdgeS004G033082F02AtanPositive : QI := ⟨((2208144144422274918637169215164279125388766067382101934094776244128013114083437839073736238619201036518907292691117783638427435070768847136298309572934014808113842997254622403 : Rat) / (477313995361328125 * 2 ^ 520)), ((2208144144423764972921772996531754623119959037405403671391710481334378517740377402705834941869135996942123852971040696552400031421524772323278117899192228592773873890636657469 : Rat) / (477313995361328125 * 2 ^ 520))⟩
def q11EdgeS004G033082F02AtanValue : QI := ⟨((740960978515 : Rat) / 549755813888), ((185240244629 : Rat) / 137438953472)⟩
private theorem root158SharedFracBridge_696b9c9c7e06bd83 : q11EdgeS004G033082F02AtanSeries.lo = N3.frac (-377640880574315074743451284453719367728265590007874205513025282333499165802741986570457321763263155827304615469513327906169436891558751911918251449233731800781) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G033082F02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_56715885d95ef710 : q11EdgeS004G033082F02AtanSeries.hi = N3.frac (-377640880558690723248378430953237448320627039904246086317841468074741423262018901465824775888393585113014274853995874756166933115456567753958140918873440334131) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G033082F02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G033082F02AtanSeries_exact : atser q11EdgeS004G033082F02AtanRatio = q11EdgeS004G033082F02AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G033082F02AtanRatio q11EdgeS004G033082F02AtanDown q11EdgeS004G033082F02AtanUp q11EdgeS004G033082F02AtanH0 q11EdgeS004G033082F02AtanP6 q11EdgeS004G033082F02AtanSeries
    q11EdgeS004G033082F02AtanDown_exact q11EdgeS004G033082F02AtanUp_exact q11EdgeS004G033082F02AtanH0_exact q11EdgeS004G033082F02AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G033082F02AtanDown = N3.frac (-24173913501) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G033082F02AtanUp = N3.frac (-6043478375) (274877906944) := rfl
  have hBridge6 : q11EdgeS004G033082F02AtanH0 = N3.frac (994006060756375110198466611732783545202816928225713926656653156566485935737627887907026439604867462699304232366784514356517) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_0637eb5aa153cb37
  have hBridge7 : q11EdgeS004G033082F02AtanP6 = N3.frac (39825713521665360316997994494660483800147447510005373763338894810724888792960912134241903058943134960496436466356771915462001) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_da87ba7e0d4106a4
  have hInt8 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-24173913501 : Int) * 1 < (0 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 24173913500 rfl
  have hBridge11 : q11EdgeS004G033082F02AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (-24173913501 : Int) * (994006060756375110198466611732783545202816928225713926656653156566485935737627887907026439604867462699304232366784514356517 : Int) * (((385 * 2 ^ 440 : Nat) : Int) : Int) = (-24029016532194362548247074814864861147689019924466933866968991532996841166054461193189781081128066661862324486117853355560734633636017 : Int) * 1099511627776 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G033082F02AtanDown * q11EdgeS004G033082F02AtanH0) = N3.frac (-24029016532194362548247074814864861147689019924466933866968991532996841166054461193189781081128066661862324486117853355560734633636017) (((385 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS004G033082F02AtanDown) = N3.frac (24173913501) (1099511627776) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-24173913501) (1099511627776))
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (24173913501 : Int) * (39825713521665360316997994494660483800147447510005373763338894810724888792960912134241903058943134960496436466356771915462001 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (962743353788344509771107458904396741747576167152807737400129288103401228788881387607225064756518649012809907156450700889964496626375501 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS004G033082F02AtanDown) * q11EdgeS004G033082F02AtanP6) = N3.frac (962743353788344509771107458904396741747576167152807737400129288103401228788881387607225064756518649012809907156450700889964496626375501) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (962743353788344509771107458904396741747576167152807737400129288103401228788881387607225064756518649012809907156450700889964496626375501 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (962743353788344509771107458904396741747576167152807737400129288103401228788881387607225064756518649012809907156450700889964496626375501 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS004G033082F02AtanDown) * q11EdgeS004G033082F02AtanP6) / (13 : Rat)) = N3.frac (962743353788344509771107458904396741747576167152807737400129288103401228788881387607225064756518649012809907156450700889964496626375501) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt33 : ((-24029016532194362548247074814864861147689019924466933866968991532996841166054461193189781081128066661862324486117853355560734633636017 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (962743353788344509771107458904396741747576167152807737400129288103401228788881387607225064756518649012809907156450700889964496626375501 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (-377640880574315074743451284453719367728265590007874205513025282333499165802741986570457321763263155827304615469513327906169436891558751911918251449233731800781 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS004G033082F02AtanDown * q11EdgeS004G033082F02AtanH0) - (((-q11EdgeS004G033082F02AtanDown) * q11EdgeS004G033082F02AtanP6) / (13 : Rat))) = N3.frac (-377640880574315074743451284453719367728265590007874205513025282333499165802741986570457321763263155827304615469513327906169436891558751911918251449233731800781) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt36 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt38 : ((-24029016532194362548247074814864861147689019924466933866968991532996841166054461193189781081128066661862324486117853355560734633636017 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (962743353788344509771107458904396741747576167152807737400129288103401228788881387607225064756518649012809907156450700889964496626375501 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (-377640880574315074742709972071302342455741837264517820021879648684791503844943887018617702817095717158847052169650808546429573263048284872232978786831422665011 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS004G033082F02AtanDown * q11EdgeS004G033082F02AtanH0) + (((-q11EdgeS004G033082F02AtanDown) * q11EdgeS004G033082F02AtanP6) / (13 : Rat))) = N3.frac (-377640880574315074742709972071302342455741837264517820021879648684791503844943887018617702817095717158847052169650808546429573263048284872232978786831422665011) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-6043478375 : Int) * 1099511627776 - (-24173913501 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge44 : (q11EdgeS004G033082F02AtanUp - q11EdgeS004G033082F02AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt48 : ((-377640880574315074742709972071302342455741837264517820021879648684791503844943887018617702817095717158847052169650808546429573263048284872232978786831422665011 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 520 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (-377640880558690723248378430953237448320627039904246086317841468074741423262018901465824775888393585113014274853995874756166933115456567753958140918873440334131 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS004G033082F02AtanDown * q11EdgeS004G033082F02AtanH0) + (((-q11EdgeS004G033082F02AtanDown) * q11EdgeS004G033082F02AtanP6) / (13 : Rat))) + (q11EdgeS004G033082F02AtanUp - q11EdgeS004G033082F02AtanDown)) = N3.frac (-377640880558690723248378430953237448320627039904246086317841468074741423262018901465824775888393585113014274853995874756166933115456567753958140918873440334131) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS004G033082F02AtanSeries.lo = N3.frac (-377640880574315074743451284453719367728265590007874205513025282333499165802741986570457321763263155827304615469513327906169436891558751911918251449233731800781) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_696b9c9c7e06bd83
  have hBridge53 : q11EdgeS004G033082F02AtanSeries.hi = N3.frac (-377640880558690723248378430953237448320627039904246086317841468074741423262018901465824775888393585113014274853995874756166933115456567753958140918873440334131) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_56715885d95ef710
  have hInt54 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt56 : (-377640880574315074743451284453719367728265590007874205513025282333499165802741986570457321763263155827304615469513327906169436891558751911918251449233731800781 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (-377640880574315074743451284453719367728265590007874205513025282333499165802741986570457321763263155827304615469513327906169436891558751911918251449233731800781 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS004G033082F02AtanDown * q11EdgeS004G033082F02AtanH0) - (((-q11EdgeS004G033082F02AtanDown) * q11EdgeS004G033082F02AtanP6) / (13 : Rat))) = q11EdgeS004G033082F02AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt60 : (-377640880558690723248378430953237448320627039904246086317841468074741423262018901465824775888393585113014274853995874756166933115456567753958140918873440334131 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (-377640880558690723248378430953237448320627039904246086317841468074741423262018901465824775888393585113014274853995874756166933115456567753958140918873440334131 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS004G033082F02AtanDown * q11EdgeS004G033082F02AtanH0) + (((-q11EdgeS004G033082F02AtanDown) * q11EdgeS004G033082F02AtanP6) / (13 : Rat))) + (q11EdgeS004G033082F02AtanUp - q11EdgeS004G033082F02AtanDown)) = q11EdgeS004G033082F02AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_63514495bd9c58dd : q11EdgeS004G033082F02AtanShifted.lo = N3.frac (365341742071845797083415177671771967124130393581121457474243035016135046804715828677115182700798629074435622212544111313117753112141346244100645171826621174840405164338646211) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G033082F02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_774ae9296bbc785b : q11EdgeS004G033082F02AtanShifted.hi = N3.frac (365341742073335851359827299042987369825615356388112127892755125502277680825973455660553311125230891424056799086421449073820255535868052353379887313578756763384481417428267837) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G033082F02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G033082F02AtanShifted_exact : atanS q11EdgeS004G033082F02AtanReduced = q11EdgeS004G033082F02AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G033082F02AtanReduced q11EdgeS004G033082F02AtanRatio q11EdgeS004G033082F02AtanIndex q11EdgeS004G033082F02AtanSeries q11EdgeS004G033082F02AtanShifted
    q11EdgeS004G033082F02AtanIndex_exact q11EdgeS004G033082F02AtanRatio_exact q11EdgeS004G033082F02AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS004G033082F02AtanSeries.lo = N3.frac (-377640880574315074743451284453719367728265590007874205513025282333499165802741986570457321763263155827304615469513327906169436891558751911918251449233731800781) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_696b9c9c7e06bd83
  have hBridge9 : q11EdgeS004G033082F02AtanSeries.hi = N3.frac (-377640880558690723248378430953237448320627039904246086317841468074741423262018901465824775888393585113014274853995874756166933115456567753958140918873440334131) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_56715885d95ef710
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt12 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt13 : ((244978663126864154172 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (-377640880574315074743451284453719367728265590007874205513025282333499165802741986570457321763263155827304615469513327906169436891558751911918251449233731800781 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (365341742071845797083415177671771967124130393581121457474243035016135046804715828677115182700798629074435622212544111313117753112141346244100645171826621174840405164338646211 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS004G033082F02AtanSeries.lo) = N3.frac (365341742071845797083415177671771967124130393581121457474243035016135046804715828677115182700798629074435622212544111313117753112141346244100645171826621174840405164338646211) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt17 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt18 : ((244978663126864154174 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (-377640880558690723248378430953237448320627039904246086317841468074741423262018901465824775888393585113014274853995874756166933115456567753958140918873440334131 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (365341742073335851359827299042987369825615356388112127892755125502277680825973455660553311125230891424056799086421449073820255535868052353379887313578756763384481417428267837 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS004G033082F02AtanSeries.hi) = N3.frac (365341742073335851359827299042987369825615356388112127892755125502277680825973455660553311125230891424056799086421449073820255535868052353379887313578756763384481417428267837) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS004G033082F02AtanShifted.lo = N3.frac (365341742071845797083415177671771967124130393581121457474243035016135046804715828677115182700798629074435622212544111313117753112141346244100645171826621174840405164338646211) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_63514495bd9c58dd
  have hBridge21 : q11EdgeS004G033082F02AtanShifted.hi = N3.frac (365341742073335851359827299042987369825615356388112127892755125502277680825973455660553311125230891424056799086421449073820255535868052353379887313578756763384481417428267837) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_774ae9296bbc785b
  have hInt22 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt23 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt24 : (365341742071845797083415177671771967124130393581121457474243035016135046804715828677115182700798629074435622212544111313117753112141346244100645171826621174840405164338646211 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (365341742071845797083415177671771967124130393581121457474243035016135046804715828677115182700798629074435622212544111313117753112141346244100645171826621174840405164338646211 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS004G033082F02AtanSeries.lo) = q11EdgeS004G033082F02AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt27 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt28 : (365341742073335851359827299042987369825615356388112127892755125502277680825973455660553311125230891424056799086421449073820255535868052353379887313578756763384481417428267837 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (365341742073335851359827299042987369825615356388112127892755125502277680825973455660553311125230891424056799086421449073820255535868052353379887313578756763384481417428267837 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS004G033082F02AtanSeries.hi) = q11EdgeS004G033082F02AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS004G033082F02AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_5b557f6f7ef56c00 : q11EdgeS004G033082F02AtanPositive.lo = N3.frac (2208144144422274918637169215164279125388766067382101934094776244128013114083437839073736238619201036518907292691117783638427435070768847136298309572934014808113842997254622403) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G033082F02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_3e53d8ba7ad0f1c5 : q11EdgeS004G033082F02AtanPositive.hi = N3.frac (2208144144423764972921772996531754623119959037405403671391710481334378517740377402705834941869135996942123852971040696552400031421524772323278117899192228592773873890636657469) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G033082F02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G033082F02AtanPositive_exact : atanP q11EdgeS004G033082F02AtanMagnitude = q11EdgeS004G033082F02AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G033082F02AtanMagnitude q11EdgeS004G033082F02AtanReduced q11EdgeS004G033082F02AtanShifted q11EdgeS004G033082F02AtanPositive
    q11EdgeS004G033082F02AtanReduced_exact q11EdgeS004G033082F02AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G033082F02AtanMagnitude = N3.frac (1762229470665793689581) (399616412787500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (399616412787500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 399616412787499999999 rfl
  have hInt7 : (1 : Int) * 399616412787500000000 < (1762229470665793689581 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1362613057878293689580 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS004G033082F02AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS004G033082F02AtanShifted.lo = N3.frac (365341742071845797083415177671771967124130393581121457474243035016135046804715828677115182700798629074435622212544111313117753112141346244100645171826621174840405164338646211) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_63514495bd9c58dd
  have hBridge24 : q11EdgeS004G033082F02AtanShifted.hi = N3.frac (365341742073335851359827299042987369825615356388112127892755125502277680825973455660553311125230891424056799086421449073820255535868052353379887313578756763384481417428267837) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_774ae9296bbc785b
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt32 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt33 : ((157079632679489661923 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) - (365341742073335851359827299042987369825615356388112127892755125502277680825973455660553311125230891424056799086421449073820255535868052353379887313578756763384481417428267837 : Int) * 100000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (2208144144422274918637169215164279125388766067382101934094776244128013114083437839073736238619201036518907292691117783638427435070768847136298309572934014808113842997254622403 : Int) * 100000000000000000000 * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G033082F02AtanShifted.hi) = N3.frac (2208144144422274918637169215164279125388766067382101934094776244128013114083437839073736238619201036518907292691117783638427435070768847136298309572934014808113842997254622403) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt42 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt43 : ((314159265358979323847 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) - (365341742071845797083415177671771967124130393581121457474243035016135046804715828677115182700798629074435622212544111313117753112141346244100645171826621174840405164338646211 : Int) * 200000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (2208144144423764972921772996531754623119959037405403671391710481334378517740377402705834941869135996942123852971040696552400031421524772323278117899192228592773873890636657469 : Int) * 200000000000000000000 * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G033082F02AtanShifted.lo) = N3.frac (2208144144423764972921772996531754623119959037405403671391710481334378517740377402705834941869135996942123852971040696552400031421524772323278117899192228592773873890636657469) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS004G033082F02AtanPositive.lo = N3.frac (2208144144422274918637169215164279125388766067382101934094776244128013114083437839073736238619201036518907292691117783638427435070768847136298309572934014808113842997254622403) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5b557f6f7ef56c00
  have hBridge46 : q11EdgeS004G033082F02AtanPositive.hi = N3.frac (2208144144423764972921772996531754623119959037405403671391710481334378517740377402705834941869135996942123852971040696552400031421524772323278117899192228592773873890636657469) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3e53d8ba7ad0f1c5
  have hInt47 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt48 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt49 : (2208144144422274918637169215164279125388766067382101934094776244128013114083437839073736238619201036518907292691117783638427435070768847136298309572934014808113842997254622403 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (2208144144422274918637169215164279125388766067382101934094776244128013114083437839073736238619201036518907292691117783638427435070768847136298309572934014808113842997254622403 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G033082F02AtanShifted.hi) = q11EdgeS004G033082F02AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt52 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt53 : (2208144144423764972921772996531754623119959037405403671391710481334378517740377402705834941869135996942123852971040696552400031421524772323278117899192228592773873890636657469 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (2208144144423764972921772996531754623119959037405403671391710481334378517740377402705834941869135996942123852971040696552400031421524772323278117899192228592773873890636657469 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G033082F02AtanShifted.lo) = q11EdgeS004G033082F02AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS004G033082F02AtanValue_exact : atanI q11EdgeS004G033082F02AtanArgument = q11EdgeS004G033082F02AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G033082F02AtanArgument q11EdgeS004G033082F02AtanMagnitude q11EdgeS004G033082F02AtanPositive q11EdgeS004G033082F02AtanValue
    q11EdgeS004G033082F02AtanMagnitude_exact q11EdgeS004G033082F02AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G033082F02AtanArgument = N3.frac (1762229470665793689581) (399616412787500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (399616412787500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 399616412787499999999 rfl
  have hInt7 : (0 : Int) * 399616412787500000000 ≤ (1762229470665793689581 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1762229470665793689581 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS004G033082F02AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G033082F02AtanPositive.lo = N3.frac (2208144144422274918637169215164279125388766067382101934094776244128013114083437839073736238619201036518907292691117783638427435070768847136298309572934014808113842997254622403) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5b557f6f7ef56c00
  have hBridge10 : q11EdgeS004G033082F02AtanPositive.hi = N3.frac (2208144144423764972921772996531754623119959037405403671391710481334378517740377402705834941869135996942123852971040696552400031421524772323278117899192228592773873890636657469) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3e53d8ba7ad0f1c5
  have hInt11 : 0 < ((477313995361328125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt12 : (1481921957030 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) ≤ (2208144144422274918637169215164279125388766067382101934094776244128013114083437839073736238619201036518907292691117783638427435070768847136298309572934014808113842997254622403 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1353825439998674610621171262107638346104465309578165838975546063813712168539358722228113370298218684636511941501794463060112006988741423885238720573243166230328577462766665728 rfl
  have hInt13 : (2208144144422274918637169215164279125388766067382101934094776244128013114083437839073736238619201036518907292691117783638427435070768847136298309572934014808113842997254622403 : Int) * 1099511627776 < ((1481921957030 : Int)+1) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 284506559253344395320430181154575029579964034466388088160841265918402796561180892490963310910896346017506843904049352480001229912474215337952207485239521769671422537233334271 rfl
  have hBridge14 : (rdn q11EdgeS004G033082F02AtanPositive.lo) = N3.frac (1481921957030) 1099511627776 := root129_rdn_cert (1481921957030 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((477313995361328125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt16 : ((1481921957032 : Int)-1) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) < (2208144144423764972921772996531754623119959037405403671391710481334378517740377402705834941869135996942123852971040696552400031421524772323278117899192228592773873890636657469 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1353825452685962431237373553065202331108501790894505317034886537574519891022795120943806390150081709120161345937451515796643520500571998710694514176512584579257458715938258943 rfl
  have hInt17 : (2208144144423764972921772996531754623119959037405403671391710481334378517740377402705834941869135996942123852971040696552400031421524772323278117899192228592773873890636657469 : Int) * 1099511627776 ≤ (1481921957032 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 284506546566056574704227890197011044575927553150048610101500792157595074077744493775270291059033321533857439468392299743469716400643640512496413881970103420742541284061741056 rfl
  have hBridge18 : (rup q11EdgeS004G033082F02AtanPositive.hi) = N3.frac (1481921957032) 1099511627776 := root129_rup_cert (1481921957032 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS004G033082F02AtanValue.lo = N3.frac (740960978515) (549755813888) := rfl
  have hBridge20 : q11EdgeS004G033082F02AtanValue.hi = N3.frac (185240244629) (137438953472) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1481921957030 : Int) * 549755813888 = (740960978515 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS004G033082F02AtanPositive.lo) = q11EdgeS004G033082F02AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1481921957032 : Int) * 137438953472 = (185240244629 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS004G033082F02AtanPositive.hi) = q11EdgeS004G033082F02AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS004G033082F02 : EV := ⟨⟨((3729257947459 : Rat) / 1099511627776), ((1864628973733 : Rat) / 549755813888)⟩, ⟨((815497427643 : Rat) / 549755813888), ((1630994855287 : Rat) / 1099511627776)⟩, ⟨((740960978515 : Rat) / 549755813888), ((185240244629 : Rat) / 137438953472)⟩⟩
theorem q11EdgeS004G033082F02AtU_exact : edge q11EdgeS004G033082F02U q11EdgeS004G033082Y = q11EdgeS004G033082F02 := by
  refine q11Edge082_exact q11EdgeS004G033082F02U q11EdgeS004G033082Y q11EdgeS004G033082F02LogArgument q11EdgeS004G033082F02AtanArgument q11EdgeS004G033082F02LogValue q11EdgeS004G033082F02AtanValue q11EdgeS004G033082F02
    q11EdgeS004G033082F02LogArgument_exact q11EdgeS004G033082F02AtanArgument_exact q11EdgeS004G033082F02LogValue_exact q11EdgeS004G033082F02AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G033082F02U = N3.frac (1762229470665793689581) (409946365931480845000) := rfl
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
  have hInt18 : (0 : Int) * 409946365931480845000 ≤ (1762229470665793689581 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1762229470665793689581 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS004G033082F02U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (81989273186296169 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 81989273186296168 rfl
  have hInt22 : (0 : Int) * 81989273186296169 ≤ (79923282557500000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 79923282557500000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G033082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G033082F02LogValue.lo = N3.frac (815497427643) (274877906944) := rfl
  have hBridge25 : q11EdgeS004G033082F02LogValue.hi = N3.frac (1630994855287) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (815497427643 : Int) * (549755813888 : Int) = (815497427643 : Int) * 2 * 274877906944 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G033082F02LogValue.lo) = N3.frac (815497427643) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1630994855287 : Int) * (1099511627776 : Int) = (1630994855287 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G033082F02LogValue.hi) = N3.frac (1630994855287) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G033082F02AtanValue.lo = N3.frac (740960978515) (549755813888) := rfl
  have hBridge37 : q11EdgeS004G033082F02AtanValue.hi = N3.frac (185240244629) (137438953472) := rfl
  have hInt38 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((815497427643 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (265741613755 : Int) * 549755813888 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G033082F02LogValue.lo) - (1 : Rat)) = N3.frac (265741613755) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (409946365931480845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (45074079610617825436811395072000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (1762229470665793689581 : Int) * (265741613755 : Int) * (45074079610617825436811395072000 : Int) = (93659540668269489869430093957331 : Int) * 409946365931480845000 * 549755813888 := rfl
  have hBridge47 : (q11EdgeS004G033082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G033082F02LogValue.lo) - (1 : Rat))) = N3.frac (93659540668269489869430093957331) (45074079610617825436811395072000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (81989273186296169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (1408564987831807044900356096 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (79923282557500000 : Int) * (740960978515 : Int) * (1408564987831807044900356096 : Int) = (1850626051560500992253515625 : Int) * 81989273186296169 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS004G033082Y * q11EdgeS004G033082F02AtanValue.lo) = N3.frac (1850626051560500992253515625) (1408564987831807044900356096) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (45074079610617825436811395072000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (1408564987831807044900356096 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (45074079610617825436811395072000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((93659540668269489869430093957331 : Int) * 1408564987831807044900356096 + (1850626051560500992253515625 : Int) * 45074079610617825436811395072000) * (45074079610617825436811395072000 : Int) = (152879574318205521621542593957331 : Int) * 45074079610617825436811395072000 * 1408564987831807044900356096 := rfl
  have hBridge57 : ((q11EdgeS004G033082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G033082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS004G033082Y * q11EdgeS004G033082F02AtanValue.lo)) = N3.frac (152879574318205521621542593957331) (45074079610617825436811395072000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1630994855287 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (531483227511 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G033082F02LogValue.hi) - (1 : Rat)) = N3.frac (531483227511) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (409946365931480845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (450740796106178254368113950720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (1762229470665793689581 : Int) * (531483227511 : Int) * (450740796106178254368113950720000 : Int) = (936595406684457128164966733262891 : Int) * 409946365931480845000 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS004G033082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G033082F02LogValue.hi) - (1 : Rat))) = N3.frac (936595406684457128164966733262891) (450740796106178254368113950720000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (81989273186296169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (352141246957951761225089024 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (79923282557500000 : Int) * (185240244629 : Int) * (352141246957951761225089024 : Int) = (462656512890749648708359375 : Int) * 81989273186296169 * 137438953472 := rfl
  have hBridge72 : (q11EdgeS004G033082Y * q11EdgeS004G033082F02AtanValue.hi) = N3.frac (462656512890749648708359375) (352141246957951761225089024) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (450740796106178254368113950720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (352141246957951761225089024 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (450740796106178254368113950720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((936595406684457128164966733262891 : Int) * 352141246957951761225089024 + (462656512890749648708359375 : Int) * 450740796106178254368113950720000) * (450740796106178254368113950720000 : Int) = (1528795743184616678511666733262891 : Int) * 450740796106178254368113950720000 * 352141246957951761225089024 := rfl
  have hBridge77 : ((q11EdgeS004G033082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G033082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS004G033082Y * q11EdgeS004G033082F02AtanValue.hi)) = N3.frac (1528795743184616678511666733262891) (450740796106178254368113950720000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (45074079610617825436811395072000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (3729257947459 : Int) * 45074079610617825436811395072000 ≤ (152879574318205521621542593957331 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 15924838052237222233361776377856 rfl
  have hInt80 : (152879574318205521621542593957331 : Int) * 1099511627776 < ((3729257947459 : Int)+1) * 45074079610617825436811395072000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 29149241558380603203449618694143 rfl
  have hBridge81 : (rdn ((q11EdgeS004G033082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G033082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS004G033082Y * q11EdgeS004G033082F02AtanValue.lo))) = N3.frac (3729257947459) 1099511627776 := root129_rdn_cert (3729257947459 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (450740796106178254368113950720000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((3729257947466 : Int)-1) * 450740796106178254368113950720000 < (1528795743184616678511666733262891 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 271161182711868491410328220860415 rfl
  have hInt84 : (1528795743184616678511666733262891 : Int) * 1099511627776 ≤ (3729257947466 : Int) * 450740796106178254368113950720000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 179579613394309762957785729859584 rfl
  have hBridge85 : (rup ((q11EdgeS004G033082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G033082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS004G033082Y * q11EdgeS004G033082F02AtanValue.hi))) = N3.frac (3729257947466) 1099511627776 := root129_rup_cert (3729257947466 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G033082F02.g.lo = N3.frac (3729257947459) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (3729257947459 : Int) * 1099511627776 = (3729257947459 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G033082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G033082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS004G033082Y * q11EdgeS004G033082F02AtanValue.lo))) = q11EdgeS004G033082F02.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G033082F02.g.hi = N3.frac (1864628973733) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (3729257947466 : Int) * 549755813888 = (1864628973733 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G033082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G033082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS004G033082Y * q11EdgeS004G033082F02AtanValue.hi))) = q11EdgeS004G033082F02.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G033082F02.l.lo = N3.frac (815497427643) (549755813888) := rfl
  have hInt97 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (815497427643 : Int) * 549755813888 = (815497427643 : Int) * 549755813888 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G033082F02LogValue.lo) = q11EdgeS004G033082F02.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G033082F02.l.hi = N3.frac (1630994855287) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1630994855287 : Int) * 1099511627776 = (1630994855287 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G033082F02LogValue.hi) = q11EdgeS004G033082F02.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G033082F02.a.lo = N3.frac (740960978515) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (740960978515 : Int) * 549755813888 = (740960978515 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS004G033082F02AtanValue.lo = q11EdgeS004G033082F02.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G033082F02.a.hi = N3.frac (185240244629) (137438953472) := rfl
  have hInt112 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (185240244629 : Int) * 137438953472 = (185240244629 : Int) * 137438953472 := rfl
  have hBridge115 : q11EdgeS004G033082F02AtanValue.hi = q11EdgeS004G033082F02.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G033082F02_exact : edge (q11EdgeS004G033082X + frequencyEdge 2) q11EdgeS004G033082Y = q11EdgeS004G033082F02 := by
  rw [q11EdgeS004G033082F02U_exact]
  exact q11EdgeS004G033082F02AtU_exact

end Li2Lean.P0.Q11Data
end
