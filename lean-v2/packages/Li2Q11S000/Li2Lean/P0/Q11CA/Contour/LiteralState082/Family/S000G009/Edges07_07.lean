/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S000G009.Coordinates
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
def q11EdgeS000G009082P07U : Rat := ((200208171093021930283 : Rat) / 156258295880628975625)
def q11EdgeS000G009082P07LogArgument : Rat := ((40090109339226243788829479924575312460089 : Rat) / 24416655031518190293025511460336844140625)
def q11EdgeS000G009082P07AtanArgument : Rat := ((200208171093021930283 : Rat) / 2607214378125000000)
theorem q11EdgeS000G009082P07U_exact : q11EdgeS000G009082X - pinnedEdge 7 = q11EdgeS000G009082P07U := by
  have hBridge1 : q11EdgeS000G009082X = N3.frac (3007990031669836222889) (1250066367045031805000) := rfl
  have hBridge2 : pinnedEdge 7 = N3.frac (36) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1250066367045031805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (156258295880628975625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((3007990031669836222889 : Int) * 32 - (36 : Int) * 1250066367045031805000) * (156258295880628975625 : Int) = (200208171093021930283 : Int) * 1250066367045031805000 * 32 := rfl
  have hBridge7 : (q11EdgeS000G009082X - pinnedEdge 7) = N3.frac (200208171093021930283) (156258295880628975625) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS000G009082P07U = N3.frac (200208171093021930283) (156258295880628975625) := rfl
  have hInt9 : (156258295880628975625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (156258295880628975625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (200208171093021930283 : Int) * 156258295880628975625 = (200208171093021930283 : Int) * 156258295880628975625 := rfl
  have hBridge12 : (q11EdgeS000G009082X - pinnedEdge 7) = q11EdgeS000G009082P07U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS000G009082P07LogArgument_exact : q11EdgeS000G009082P07U ^ 2 + q11EdgeS000G009082Y ^ 2 = q11EdgeS000G009082P07LogArgument := by
  have hBridge1 : q11EdgeS000G009082P07U = N3.frac (200208171093021930283) (156258295880628975625) := rfl
  have hInt2 : (156258295880628975625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (156258295880628975625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (24416655031518190293025511460336844140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (200208171093021930283 : Int) * (200208171093021930283 : Int) * (24416655031518190293025511460336844140625 : Int) = (40083311772412742058350964299575312460089 : Int) * 156258295880628975625 * 156258295880628975625 := rfl
  have hBridge6 : (q11EdgeS000G009082P07U * q11EdgeS000G009082P07U) = N3.frac (40083311772412742058350964299575312460089) (24416655031518190293025511460336844140625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G009082P07U ^ 2) = (q11EdgeS000G009082P07U * q11EdgeS000G009082P07U) := pow_two q11EdgeS000G009082P07U
  have hBridge8 : (q11EdgeS000G009082P07U ^ 2) = N3.frac (40083311772412742058350964299575312460089) (24416655031518190293025511460336844140625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G009082Y = N3.frac (4171543005000000) (250013273409006361) := rfl
  have hInt10 : (250013273409006361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (250013273409006361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (62506636880686567150145309338462321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4171543005000000 : Int) * (4171543005000000 : Int) * (62506636880686567150145309338462321 : Int) = (17401771042564430025000000000000 : Int) * 250013273409006361 * 250013273409006361 := rfl
  have hBridge14 : (q11EdgeS000G009082Y * q11EdgeS000G009082Y) = N3.frac (17401771042564430025000000000000) (62506636880686567150145309338462321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS000G009082Y ^ 2) = (q11EdgeS000G009082Y * q11EdgeS000G009082Y) := pow_two q11EdgeS000G009082Y
  have hBridge16 : (q11EdgeS000G009082Y ^ 2) = N3.frac (17401771042564430025000000000000) (62506636880686567150145309338462321) := hBridge15.trans hBridge14
  have hInt17 : (24416655031518190293025511460336844140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (62506636880686567150145309338462321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (24416655031518190293025511460336844140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((40083311772412742058350964299575312460089 : Int) * 62506636880686567150145309338462321 + (17401771042564430025000000000000 : Int) * 24416655031518190293025511460336844140625) * (24416655031518190293025511460336844140625 : Int) = (40090109339226243788829479924575312460089 : Int) * 24416655031518190293025511460336844140625 * 62506636880686567150145309338462321 := rfl
  have hBridge21 : ((q11EdgeS000G009082P07U ^ 2) + (q11EdgeS000G009082Y ^ 2)) = N3.frac (40090109339226243788829479924575312460089) (24416655031518190293025511460336844140625) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G009082P07LogArgument = N3.frac (40090109339226243788829479924575312460089) (24416655031518190293025511460336844140625) := rfl
  have hInt23 : (24416655031518190293025511460336844140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (24416655031518190293025511460336844140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (40090109339226243788829479924575312460089 : Int) * 24416655031518190293025511460336844140625 = (40090109339226243788829479924575312460089 : Int) * 24416655031518190293025511460336844140625 := rfl
  have hBridge26 : ((q11EdgeS000G009082P07U ^ 2) + (q11EdgeS000G009082Y ^ 2)) = q11EdgeS000G009082P07LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G009082P07AtanArgument_exact : q11EdgeS000G009082P07U / q11EdgeS000G009082Y = q11EdgeS000G009082P07AtanArgument := by
  have hBridge1 : q11EdgeS000G009082P07U = N3.frac (200208171093021930283) (156258295880628975625) := rfl
  have hBridge2 : q11EdgeS000G009082Y = N3.frac (4171543005000000) (250013273409006361) := rfl
  have hInt3 : (156258295880628975625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (250013273409006361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2607214378125000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4171543005000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (200208171093021930283 : Int) * 250013273409006361 * (2607214378125000000 : Int) = (200208171093021930283 : Int) * 156258295880628975625 * (4171543005000000 : Int) := rfl
  have hBridge8 : (q11EdgeS000G009082P07U / q11EdgeS000G009082Y) = N3.frac (200208171093021930283) (2607214378125000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G009082P07AtanArgument = N3.frac (200208171093021930283) (2607214378125000000) := rfl
  have hInt10 : (2607214378125000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (2607214378125000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (200208171093021930283 : Int) * 2607214378125000000 = (200208171093021930283 : Int) * 2607214378125000000 := rfl
  have hBridge13 : (q11EdgeS000G009082P07U / q11EdgeS000G009082Y) = q11EdgeS000G009082P07AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G009082P07LogK : Int := 1
def q11EdgeS000G009082P07LogDown : Rat := ((451326577293 : Rat) / 549755813888)
def q11EdgeS000G009082P07LogUp : Rat := ((902653154587 : Rat) / 1099511627776)
def q11EdgeS000G009082P07LogY : Rat := ((-98429236595 : Rat) / 1001082391181)
theorem q11EdgeS000G009082P07LogK_exact : logRed q11EdgeS000G009082P07LogArgument = q11EdgeS000G009082P07LogK := by
  have hBridge1 : q11EdgeS000G009082P07LogArgument = N3.frac (40090109339226243788829479924575312460089) (24416655031518190293025511460336844140625) := rfl
  have hInt2 : (24416655031518190293025511460336844140625 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-11356420588943692565873369535313894725941 : Int) * 40090109339226243788829479924575312460089 + (18646294610186991924903678145500005709678 : Int) * 24416655031518190293025511460336844140625 = 1 := rfl
  have hBridge4 : q11EdgeS000G009082P07LogArgument.num = (40090109339226243788829479924575312460089 : Int) ∧ q11EdgeS000G009082P07LogArgument.den = (24416655031518190293025511460336844140625 : Nat) := N3.canonical hInt2 (-11356420588943692565873369535313894725941) (18646294610186991924903678145500005709678) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 134 ≤ 40090109339226243788829479924575312460089 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (40090109339226243788829479924575312460089 : Nat) < 2 ^ (134 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 40090109339226243788829479924575312460089 = 134 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 134 ≤ 24416655031518190293025511460336844140625 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (24416655031518190293025511460336844140625 : Nat) < 2 ^ (134 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 24416655031518190293025511460336844140625 = 134 := N3.log2 hInt8 hInt9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : 0 ≤ (0 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hInt13 : ((2 : Int) ^ 0) = 1 := rfl
  have hBridge14 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (0 : Int) = (1 : Rat) := hBridge14
  have hBridge16 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge15.trans hBridge11
  have hInt17 : (24416655031518190293025511460336844140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (24416655031518190293025511460336844140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (40090109339226243788829479924575312460089 : Int) * 1 * (24416655031518190293025511460336844140625 : Int) = (40090109339226243788829479924575312460089 : Int) * 24416655031518190293025511460336844140625 * (1 : Int) := rfl
  have hBridge22 : (q11EdgeS000G009082P07LogArgument / pow2z (0 : Int)) = N3.frac (40090109339226243788829479924575312460089) (24416655031518190293025511460336844140625) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt40 : 0 < (24416655031518190293025511460336844140625 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 24416655031518190293025511460336844140624 rfl
  have hInt41 : (4 : Int) * 24416655031518190293025511460336844140625 < (40090109339226243788829479924575312460089 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 22603707891605970194386393932378560817766 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS000G009082P07LogArgument / pow2z (0 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (134 : Int) - 134 = 0 := rfl
  have he : (Nat.log2 q11EdgeS000G009082P07LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G009082P07LogArgument.den : Int) = 0 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 40090109339226243788829479924575312460089 : Int) - (Nat.log2 24416655031518190293025511460336844140625 : Int)) = 0
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS000G009082P07LogArgument (0) he hBridge42
theorem q11EdgeS000G009082P07LogDown_exact : rdn (q11EdgeS000G009082P07LogArgument / pow2z q11EdgeS000G009082P07LogK) = q11EdgeS000G009082P07LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G009082P07LogK = pow2z (1 : Int) := by simp only [q11EdgeS000G009082P07LogK]
  have hBridge8 : pow2z q11EdgeS000G009082P07LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G009082P07LogArgument = N3.frac (40090109339226243788829479924575312460089) (24416655031518190293025511460336844140625) := rfl
  have hInt10 : (24416655031518190293025511460336844140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (48833310063036380586051022920673688281250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (40090109339226243788829479924575312460089 : Int) * 1 * (48833310063036380586051022920673688281250 : Int) = (40090109339226243788829479924575312460089 : Int) * 24416655031518190293025511460336844140625 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS000G009082P07LogArgument / pow2z q11EdgeS000G009082P07LogK) = N3.frac (40090109339226243788829479924575312460089) (48833310063036380586051022920673688281250) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (48833310063036380586051022920673688281250 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (902653154586 : Int) * 48833310063036380586051022920673688281250 ≤ (40090109339226243788829479924575312460089 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 14419626911467809867019545098338528519564 rfl
  have hInt18 : (40090109339226243788829479924575312460089 : Int) * 1099511627776 < ((902653154586 : Int)+1) * 48833310063036380586051022920673688281250 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 34413683151568570719031477822335159761685 rfl
  have hBridge19 : (rdn (q11EdgeS000G009082P07LogArgument / pow2z q11EdgeS000G009082P07LogK)) = N3.frac (902653154586) 1099511627776 := root129_rdn_cert (902653154586 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G009082P07LogDown = N3.frac (451326577293) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (902653154586 : Int) * 549755813888 = (451326577293 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS000G009082P07LogArgument / pow2z q11EdgeS000G009082P07LogK)) = q11EdgeS000G009082P07LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G009082P07LogUp_exact : rup (q11EdgeS000G009082P07LogArgument / pow2z q11EdgeS000G009082P07LogK) = q11EdgeS000G009082P07LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G009082P07LogK = pow2z (1 : Int) := by simp only [q11EdgeS000G009082P07LogK]
  have hBridge8 : pow2z q11EdgeS000G009082P07LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G009082P07LogArgument = N3.frac (40090109339226243788829479924575312460089) (24416655031518190293025511460336844140625) := rfl
  have hInt10 : (24416655031518190293025511460336844140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (48833310063036380586051022920673688281250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (40090109339226243788829479924575312460089 : Int) * 1 * (48833310063036380586051022920673688281250 : Int) = (40090109339226243788829479924575312460089 : Int) * 24416655031518190293025511460336844140625 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS000G009082P07LogArgument / pow2z q11EdgeS000G009082P07LogK) = N3.frac (40090109339226243788829479924575312460089) (48833310063036380586051022920673688281250) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (48833310063036380586051022920673688281250 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((902653154587 : Int)-1) * 48833310063036380586051022920673688281250 < (40090109339226243788829479924575312460089 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 14419626911467809867019545098338528519563 rfl
  have hInt18 : (40090109339226243788829479924575312460089 : Int) * 1099511627776 ≤ (902653154587 : Int) * 48833310063036380586051022920673688281250 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 34413683151568570719031477822335159761686 rfl
  have hBridge19 : (rup (q11EdgeS000G009082P07LogArgument / pow2z q11EdgeS000G009082P07LogK)) = N3.frac (902653154587) 1099511627776 := root129_rup_cert (902653154587 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G009082P07LogUp = N3.frac (902653154587) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (902653154587 : Int) * 1099511627776 = (902653154587 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS000G009082P07LogArgument / pow2z q11EdgeS000G009082P07LogK)) = q11EdgeS000G009082P07LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G009082P07LogY_exact : logCoordinate q11EdgeS000G009082P07LogDown = q11EdgeS000G009082P07LogY := by
  have hBridge1 : q11EdgeS000G009082P07LogDown = N3.frac (451326577293) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((451326577293 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-98429236595 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS000G009082P07LogDown - (1 : Rat)) = N3.frac (-98429236595) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((451326577293 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (1001082391181 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS000G009082P07LogDown + (1 : Rat)) = N3.frac (1001082391181) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1001082391181 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1001082391181 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-98429236595 : Int) * 549755813888 * (1001082391181 : Int) = (-98429236595 : Int) * 549755813888 * (1001082391181 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G009082P07LogDown - (1 : Rat)) / (q11EdgeS000G009082P07LogDown + (1 : Rat))) = N3.frac (-98429236595) (1001082391181) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G009082P07LogDown = ((q11EdgeS000G009082P07LogDown - (1 : Rat)) / (q11EdgeS000G009082P07LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G009082P07LogDown = N3.frac (-98429236595) (1001082391181) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G009082P07LogY = N3.frac (-98429236595) (1001082391181) := rfl
  have hInt23 : (1001082391181 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1001082391181 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-98429236595 : Int) * 1001082391181 = (-98429236595 : Int) * 1001082391181 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G009082P07LogDown = q11EdgeS000G009082P07LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G009082P07LogH0 : Rat := ((702808250653058609544889895960118541784250810827532614654488405784232610486625205241381279367452175159027331556275522763868 : Rat) / 700537611970654250188073513970813839579085975906163119172592708423157104644058602001215094106676467805591653925250045592093)
def q11EdgeS000G009082P07LogH1 : Rat := ((234368801204739964002506118805718225142294734038854410834535267964322845552856027343944788040281511 : Rat) / 699023559143698879397306697559187814934827987859325408257503735751732976359488002899736337774288213)
def q11EdgeS000G009082P07LogH2 : Rat := ((702365793580866815895999891115685556164302363384516926511340168562624935008 : Rat) / 3487563892989041398631116800328927931418040329154797853773361040497198225665)
def q11EdgeS000G009082P07LogH3 : Rat := ((100182852747288939064772370831962715031947742877279 : Rat) / 696005263260690668336493539453874417384095369534853)
def q11EdgeS000G009082P07LogH4 : Rat := ((11111020324809426157068596 : Rat) / 99214429439334201950901339)
def q11EdgeS000G009082P07LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G009082P07LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G009082P07LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G009082P07LogP1 : Rat := ((9688314616674487194025 : Rat) / 1002165953932668706574761)
def q11EdgeS000G009082P07LogP2 : Rat := ((93863440111668515736809403713703717995700625 : Rat) / 1004336599221775856185416362848303632588882207121)
def q11EdgeS000G009082P07LogP3 : Rat := ((909378538805228441502409485045977540668378025538965011570188765625 : Rat) / 1006511946028583376228316536891465492472738911732986393585385581673073081)
def q11EdgeS000G009082P07LogP4 : Rat := ((8810345389596782065971987920696061668110387823360960616601815226840314154865984625390625 : Rat) / 1008692004536362019332332896910804927755884542365548929664507555197305882192623380807700343108641)
def q11EdgeS000G009082P07LogP5 : Rat := ((85357398015981183176543315780501991719672692309888557292557000385348663307692848728468324166773513425791015625 : Rat) / 1010876784950439033460423541083425453938075001307594688560739838994454696456073018760772141568075711119179875794011609801)
def q11EdgeS000G009082P07LogP6 : Rat := ((826969326839532370427352164981287131454476210842889929576147303615203309187268195210386905053401240788104491249424322194961181640625 : Rat) / 1013066297498245935262443045097828938135271287739439590130616611109916911418691933003576276309333570583011738062891346965895780606317494366832561)
theorem q11EdgeS000G009082P07LogH6_exact : hsum (q11EdgeS000G009082P07LogY ^ 2) 6 0 = q11EdgeS000G009082P07LogH6 := by
  have hBridge1 : q11EdgeS000G009082P07LogY = N3.frac (-98429236595) (1001082391181) := rfl
  have hInt2 : (1001082391181 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1001082391181 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1002165953932668706574761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-98429236595 : Int) * (-98429236595 : Int) * (1002165953932668706574761 : Int) = (9688314616674487194025 : Int) * 1001082391181 * 1001082391181 := rfl
  have hBridge6 : (q11EdgeS000G009082P07LogY * q11EdgeS000G009082P07LogY) = N3.frac (9688314616674487194025) (1002165953932668706574761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G009082P07LogY ^ 2) = (q11EdgeS000G009082P07LogY * q11EdgeS000G009082P07LogY) := pow_two q11EdgeS000G009082P07LogY
  have hBridge8 : (q11EdgeS000G009082P07LogY ^ 2) = N3.frac (9688314616674487194025) (1002165953932668706574761) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G009082P07LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G009082P07LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G009082P07LogH5_exact : hsum (q11EdgeS000G009082P07LogY ^ 2) 5 1 = q11EdgeS000G009082P07LogH5 := by
  have hBridge1 : q11EdgeS000G009082P07LogY = N3.frac (-98429236595) (1001082391181) := rfl
  have hInt2 : (1001082391181 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1001082391181 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1002165953932668706574761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-98429236595 : Int) * (-98429236595 : Int) * (1002165953932668706574761 : Int) = (9688314616674487194025 : Int) * 1001082391181 * 1001082391181 := rfl
  have hBridge6 : (q11EdgeS000G009082P07LogY * q11EdgeS000G009082P07LogY) = N3.frac (9688314616674487194025) (1002165953932668706574761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G009082P07LogY ^ 2) = (q11EdgeS000G009082P07LogY * q11EdgeS000G009082P07LogY) := pow_two q11EdgeS000G009082P07LogY
  have hBridge8 : (q11EdgeS000G009082P07LogY ^ 2) = N3.frac (9688314616674487194025) (1002165953932668706574761) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G009082P07LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G009082P07LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (1002165953932668706574761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (9688314616674487194025 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1002165953932668706574761 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G009082P07LogY ^ 2) * q11EdgeS000G009082P07LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G009082P07LogY ^ 2) * q11EdgeS000G009082P07LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G009082P07LogY ^ 2) * q11EdgeS000G009082P07LogH6)) = q11EdgeS000G009082P07LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G009082P07LogY ^ 2) 5 0 q11EdgeS000G009082P07LogH6 q11EdgeS000G009082P07LogH5 q11EdgeS000G009082P07LogH6_exact hBridge32
theorem q11EdgeS000G009082P07LogH4_exact : hsum (q11EdgeS000G009082P07LogY ^ 2) 4 2 = q11EdgeS000G009082P07LogH4 := by
  have hBridge1 : q11EdgeS000G009082P07LogY = N3.frac (-98429236595) (1001082391181) := rfl
  have hInt2 : (1001082391181 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1001082391181 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1002165953932668706574761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-98429236595 : Int) * (-98429236595 : Int) * (1002165953932668706574761 : Int) = (9688314616674487194025 : Int) * 1001082391181 * 1001082391181 := rfl
  have hBridge6 : (q11EdgeS000G009082P07LogY * q11EdgeS000G009082P07LogY) = N3.frac (9688314616674487194025) (1002165953932668706574761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G009082P07LogY ^ 2) = (q11EdgeS000G009082P07LogY * q11EdgeS000G009082P07LogY) := pow_two q11EdgeS000G009082P07LogY
  have hBridge8 : (q11EdgeS000G009082P07LogY ^ 2) = N3.frac (9688314616674487194025) (1002165953932668706574761) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G009082P07LogH4 = N3.frac (11111020324809426157068596) (99214429439334201950901339) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G009082P07LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (1002165953932668706574761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (11023825493259355772322371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (9688314616674487194025 : Int) * (1 : Int) * (11023825493259355772322371 : Int) = (9688314616674487194025 : Int) * 1002165953932668706574761 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G009082P07LogY ^ 2) * q11EdgeS000G009082P07LogH5) = N3.frac (9688314616674487194025) (11023825493259355772322371) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (11023825493259355772322371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (99214429439334201950901339 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 11023825493259355772322371 + (9688314616674487194025 : Int) * 9) * (99214429439334201950901339 : Int) = (11111020324809426157068596 : Int) * 9 * 11023825493259355772322371 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G009082P07LogY ^ 2) * q11EdgeS000G009082P07LogH5)) = N3.frac (11111020324809426157068596) (99214429439334201950901339) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (99214429439334201950901339 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (99214429439334201950901339 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11111020324809426157068596 : Int) * 99214429439334201950901339 = (11111020324809426157068596 : Int) * 99214429439334201950901339 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G009082P07LogY ^ 2) * q11EdgeS000G009082P07LogH5)) = q11EdgeS000G009082P07LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G009082P07LogY ^ 2) 4 1 q11EdgeS000G009082P07LogH5 q11EdgeS000G009082P07LogH4 q11EdgeS000G009082P07LogH5_exact hBridge32
theorem q11EdgeS000G009082P07LogH3_exact : hsum (q11EdgeS000G009082P07LogY ^ 2) 3 3 = q11EdgeS000G009082P07LogH3 := by
  have hBridge1 : q11EdgeS000G009082P07LogY = N3.frac (-98429236595) (1001082391181) := rfl
  have hInt2 : (1001082391181 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1001082391181 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1002165953932668706574761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-98429236595 : Int) * (-98429236595 : Int) * (1002165953932668706574761 : Int) = (9688314616674487194025 : Int) * 1001082391181 * 1001082391181 := rfl
  have hBridge6 : (q11EdgeS000G009082P07LogY * q11EdgeS000G009082P07LogY) = N3.frac (9688314616674487194025) (1002165953932668706574761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G009082P07LogY ^ 2) = (q11EdgeS000G009082P07LogY * q11EdgeS000G009082P07LogY) := pow_two q11EdgeS000G009082P07LogY
  have hBridge8 : (q11EdgeS000G009082P07LogY ^ 2) = N3.frac (9688314616674487194025) (1002165953932668706574761) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G009082P07LogH3 = N3.frac (100182852747288939064772370831962715031947742877279) (696005263260690668336493539453874417384095369534853) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G009082P07LogH4 = N3.frac (11111020324809426157068596) (99214429439334201950901339) := rfl
  have hInt19 : (1002165953932668706574761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (99214429439334201950901339 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (99429323322955809762356219921982059626299338504979 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (9688314616674487194025 : Int) * (11111020324809426157068596 : Int) * (99429323322955809762356219921982059626299338504979 : Int) = (107647060619018471773735844282950772235486338900 : Int) * 1002165953932668706574761 * 99214429439334201950901339 := rfl
  have hBridge23 : ((q11EdgeS000G009082P07LogY ^ 2) * q11EdgeS000G009082P07LogH4) = N3.frac (107647060619018471773735844282950772235486338900) (99429323322955809762356219921982059626299338504979) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (99429323322955809762356219921982059626299338504979 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (696005263260690668336493539453874417384095369534853 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 99429323322955809762356219921982059626299338504979 + (107647060619018471773735844282950772235486338900 : Int) * 7) * (696005263260690668336493539453874417384095369534853 : Int) = (100182852747288939064772370831962715031947742877279 : Int) * 7 * 99429323322955809762356219921982059626299338504979 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G009082P07LogY ^ 2) * q11EdgeS000G009082P07LogH4)) = N3.frac (100182852747288939064772370831962715031947742877279) (696005263260690668336493539453874417384095369534853) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (696005263260690668336493539453874417384095369534853 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (696005263260690668336493539453874417384095369534853 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (100182852747288939064772370831962715031947742877279 : Int) * 696005263260690668336493539453874417384095369534853 = (100182852747288939064772370831962715031947742877279 : Int) * 696005263260690668336493539453874417384095369534853 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G009082P07LogY ^ 2) * q11EdgeS000G009082P07LogH4)) = q11EdgeS000G009082P07LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G009082P07LogY ^ 2) 3 2 q11EdgeS000G009082P07LogH4 q11EdgeS000G009082P07LogH3 q11EdgeS000G009082P07LogH4_exact hBridge32
theorem q11EdgeS000G009082P07LogH2_exact : hsum (q11EdgeS000G009082P07LogY ^ 2) 2 4 = q11EdgeS000G009082P07LogH2 := by
  have hBridge1 : q11EdgeS000G009082P07LogY = N3.frac (-98429236595) (1001082391181) := rfl
  have hInt2 : (1001082391181 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1001082391181 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1002165953932668706574761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-98429236595 : Int) * (-98429236595 : Int) * (1002165953932668706574761 : Int) = (9688314616674487194025 : Int) * 1001082391181 * 1001082391181 := rfl
  have hBridge6 : (q11EdgeS000G009082P07LogY * q11EdgeS000G009082P07LogY) = N3.frac (9688314616674487194025) (1002165953932668706574761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G009082P07LogY ^ 2) = (q11EdgeS000G009082P07LogY * q11EdgeS000G009082P07LogY) := pow_two q11EdgeS000G009082P07LogY
  have hBridge8 : (q11EdgeS000G009082P07LogY ^ 2) = N3.frac (9688314616674487194025) (1002165953932668706574761) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G009082P07LogH2 = N3.frac (702365793580866815895999891115685556164302363384516926511340168562624935008) (3487563892989041398631116800328927931418040329154797853773361040497198225665) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G009082P07LogH3 = N3.frac (100182852747288939064772370831962715031947742877279) (696005263260690668336493539453874417384095369534853) := rfl
  have hInt19 : (1002165953932668706574761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (696005263260690668336493539453874417384095369534853 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (697512778597808279726223360065785586283608065830959570754672208099439645133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (9688314616674487194025 : Int) * (100182852747288939064772370831962715031947742877279 : Int) * (697512778597808279726223360065785586283608065830959570754672208099439645133 : Int) = (970602996611707233955306209979993976138859510711471151333592092637057975 : Int) * 1002165953932668706574761 * 696005263260690668336493539453874417384095369534853 := rfl
  have hBridge23 : ((q11EdgeS000G009082P07LogY ^ 2) * q11EdgeS000G009082P07LogH3) = N3.frac (970602996611707233955306209979993976138859510711471151333592092637057975) (697512778597808279726223360065785586283608065830959570754672208099439645133) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (697512778597808279726223360065785586283608065830959570754672208099439645133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (3487563892989041398631116800328927931418040329154797853773361040497198225665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 697512778597808279726223360065785586283608065830959570754672208099439645133 + (970602996611707233955306209979993976138859510711471151333592092637057975 : Int) * 5) * (3487563892989041398631116800328927931418040329154797853773361040497198225665 : Int) = (702365793580866815895999891115685556164302363384516926511340168562624935008 : Int) * 5 * 697512778597808279726223360065785586283608065830959570754672208099439645133 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G009082P07LogY ^ 2) * q11EdgeS000G009082P07LogH3)) = N3.frac (702365793580866815895999891115685556164302363384516926511340168562624935008) (3487563892989041398631116800328927931418040329154797853773361040497198225665) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (3487563892989041398631116800328927931418040329154797853773361040497198225665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3487563892989041398631116800328927931418040329154797853773361040497198225665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (702365793580866815895999891115685556164302363384516926511340168562624935008 : Int) * 3487563892989041398631116800328927931418040329154797853773361040497198225665 = (702365793580866815895999891115685556164302363384516926511340168562624935008 : Int) * 3487563892989041398631116800328927931418040329154797853773361040497198225665 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G009082P07LogY ^ 2) * q11EdgeS000G009082P07LogH3)) = q11EdgeS000G009082P07LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G009082P07LogY ^ 2) 2 3 q11EdgeS000G009082P07LogH3 q11EdgeS000G009082P07LogH2 q11EdgeS000G009082P07LogH3_exact hBridge32
theorem q11EdgeS000G009082P07LogH1_exact : hsum (q11EdgeS000G009082P07LogY ^ 2) 1 5 = q11EdgeS000G009082P07LogH1 := by
  have hBridge1 : q11EdgeS000G009082P07LogY = N3.frac (-98429236595) (1001082391181) := rfl
  have hInt2 : (1001082391181 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1001082391181 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1002165953932668706574761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-98429236595 : Int) * (-98429236595 : Int) * (1002165953932668706574761 : Int) = (9688314616674487194025 : Int) * 1001082391181 * 1001082391181 := rfl
  have hBridge6 : (q11EdgeS000G009082P07LogY * q11EdgeS000G009082P07LogY) = N3.frac (9688314616674487194025) (1002165953932668706574761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G009082P07LogY ^ 2) = (q11EdgeS000G009082P07LogY * q11EdgeS000G009082P07LogY) := pow_two q11EdgeS000G009082P07LogY
  have hBridge8 : (q11EdgeS000G009082P07LogY ^ 2) = N3.frac (9688314616674487194025) (1002165953932668706574761) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G009082P07LogH1 = N3.frac (234368801204739964002506118805718225142294734038854410834535267964322845552856027343944788040281511) (699023559143698879397306697559187814934827987859325408257503735751732976359488002899736337774288213) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G009082P07LogH2 = N3.frac (702365793580866815895999891115685556164302363384516926511340168562624935008) (3487563892989041398631116800328927931418040329154797853773361040497198225665) := rfl
  have hInt19 : (1002165953932668706574761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3487563892989041398631116800328927931418040329154797853773361040497198225665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (699023559143698879397306697559187814934827987859325408257503735751732976359488002899736337774288213 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (9688314616674487194025 : Int) * (702365793580866815895999891115685556164302363384516926511340168562624935008 : Int) * (699023559143698879397306697559187814934827987859325408257503735751732976359488002899736337774288213 : Int) = (1360948156840337536737219619322286830685404752412608082034022713745186766360026377366008782185440 : Int) * 1002165953932668706574761 * 3487563892989041398631116800328927931418040329154797853773361040497198225665 := rfl
  have hBridge23 : ((q11EdgeS000G009082P07LogY ^ 2) * q11EdgeS000G009082P07LogH2) = N3.frac (1360948156840337536737219619322286830685404752412608082034022713745186766360026377366008782185440) (699023559143698879397306697559187814934827987859325408257503735751732976359488002899736337774288213) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (699023559143698879397306697559187814934827987859325408257503735751732976359488002899736337774288213 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (699023559143698879397306697559187814934827987859325408257503735751732976359488002899736337774288213 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 699023559143698879397306697559187814934827987859325408257503735751732976359488002899736337774288213 + (1360948156840337536737219619322286830685404752412608082034022713745186766360026377366008782185440 : Int) * 3) * (699023559143698879397306697559187814934827987859325408257503735751732976359488002899736337774288213 : Int) = (234368801204739964002506118805718225142294734038854410834535267964322845552856027343944788040281511 : Int) * 3 * 699023559143698879397306697559187814934827987859325408257503735751732976359488002899736337774288213 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G009082P07LogY ^ 2) * q11EdgeS000G009082P07LogH2)) = N3.frac (234368801204739964002506118805718225142294734038854410834535267964322845552856027343944788040281511) (699023559143698879397306697559187814934827987859325408257503735751732976359488002899736337774288213) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (699023559143698879397306697559187814934827987859325408257503735751732976359488002899736337774288213 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (699023559143698879397306697559187814934827987859325408257503735751732976359488002899736337774288213 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (234368801204739964002506118805718225142294734038854410834535267964322845552856027343944788040281511 : Int) * 699023559143698879397306697559187814934827987859325408257503735751732976359488002899736337774288213 = (234368801204739964002506118805718225142294734038854410834535267964322845552856027343944788040281511 : Int) * 699023559143698879397306697559187814934827987859325408257503735751732976359488002899736337774288213 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G009082P07LogY ^ 2) * q11EdgeS000G009082P07LogH2)) = q11EdgeS000G009082P07LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G009082P07LogY ^ 2) 1 4 q11EdgeS000G009082P07LogH2 q11EdgeS000G009082P07LogH1 q11EdgeS000G009082P07LogH2_exact hBridge32
theorem q11EdgeS000G009082P07LogH0_exact : hsum (q11EdgeS000G009082P07LogY ^ 2) 0 6 = q11EdgeS000G009082P07LogH0 := by
  have hBridge1 : q11EdgeS000G009082P07LogY = N3.frac (-98429236595) (1001082391181) := rfl
  have hInt2 : (1001082391181 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1001082391181 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1002165953932668706574761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-98429236595 : Int) * (-98429236595 : Int) * (1002165953932668706574761 : Int) = (9688314616674487194025 : Int) * 1001082391181 * 1001082391181 := rfl
  have hBridge6 : (q11EdgeS000G009082P07LogY * q11EdgeS000G009082P07LogY) = N3.frac (9688314616674487194025) (1002165953932668706574761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G009082P07LogY ^ 2) = (q11EdgeS000G009082P07LogY * q11EdgeS000G009082P07LogY) := pow_two q11EdgeS000G009082P07LogY
  have hBridge8 : (q11EdgeS000G009082P07LogY ^ 2) = N3.frac (9688314616674487194025) (1002165953932668706574761) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G009082P07LogH0 = N3.frac (702808250653058609544889895960118541784250810827532614654488405784232610486625205241381279367452175159027331556275522763868) (700537611970654250188073513970813839579085975906163119172592708423157104644058602001215094106676467805591653925250045592093) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G009082P07LogH1 = N3.frac (234368801204739964002506118805718225142294734038854410834535267964322845552856027343944788040281511) (699023559143698879397306697559187814934827987859325408257503735751732976359488002899736337774288213) := rfl
  have hInt19 : (1002165953932668706574761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (699023559143698879397306697559187814934827987859325408257503735751732976359488002899736337774288213 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (700537611970654250188073513970813839579085975906163119172592708423157104644058602001215094106676467805591653925250045592093 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (9688314616674487194025 : Int) * (234368801204739964002506118805718225142294734038854410834535267964322845552856027343944788040281511 : Int) * (700537611970654250188073513970813839579085975906163119172592708423157104644058602001215094106676467805591653925250045592093 : Int) = (2270638682404359356816381989304702205164834921369495481895697361075505842566603240166185260775707353435677631025477171775 : Int) * 1002165953932668706574761 * 699023559143698879397306697559187814934827987859325408257503735751732976359488002899736337774288213 := rfl
  have hBridge23 : ((q11EdgeS000G009082P07LogY ^ 2) * q11EdgeS000G009082P07LogH1) = N3.frac (2270638682404359356816381989304702205164834921369495481895697361075505842566603240166185260775707353435677631025477171775) (700537611970654250188073513970813839579085975906163119172592708423157104644058602001215094106676467805591653925250045592093) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (700537611970654250188073513970813839579085975906163119172592708423157104644058602001215094106676467805591653925250045592093 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (700537611970654250188073513970813839579085975906163119172592708423157104644058602001215094106676467805591653925250045592093 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 700537611970654250188073513970813839579085975906163119172592708423157104644058602001215094106676467805591653925250045592093 + (2270638682404359356816381989304702205164834921369495481895697361075505842566603240166185260775707353435677631025477171775 : Int) * 1) * (700537611970654250188073513970813839579085975906163119172592708423157104644058602001215094106676467805591653925250045592093 : Int) = (702808250653058609544889895960118541784250810827532614654488405784232610486625205241381279367452175159027331556275522763868 : Int) * 1 * 700537611970654250188073513970813839579085975906163119172592708423157104644058602001215094106676467805591653925250045592093 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G009082P07LogY ^ 2) * q11EdgeS000G009082P07LogH1)) = N3.frac (702808250653058609544889895960118541784250810827532614654488405784232610486625205241381279367452175159027331556275522763868) (700537611970654250188073513970813839579085975906163119172592708423157104644058602001215094106676467805591653925250045592093) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (700537611970654250188073513970813839579085975906163119172592708423157104644058602001215094106676467805591653925250045592093 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (700537611970654250188073513970813839579085975906163119172592708423157104644058602001215094106676467805591653925250045592093 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (702808250653058609544889895960118541784250810827532614654488405784232610486625205241381279367452175159027331556275522763868 : Int) * 700537611970654250188073513970813839579085975906163119172592708423157104644058602001215094106676467805591653925250045592093 = (702808250653058609544889895960118541784250810827532614654488405784232610486625205241381279367452175159027331556275522763868 : Int) * 700537611970654250188073513970813839579085975906163119172592708423157104644058602001215094106676467805591653925250045592093 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G009082P07LogY ^ 2) * q11EdgeS000G009082P07LogH1)) = q11EdgeS000G009082P07LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G009082P07LogY ^ 2) 0 5 q11EdgeS000G009082P07LogH1 q11EdgeS000G009082P07LogH0 q11EdgeS000G009082P07LogH1_exact hBridge32
theorem q11EdgeS000G009082P07LogP0_exact : (q11EdgeS000G009082P07LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G009082P07LogP0 := by
  have hBridge1 : q11EdgeS000G009082P07LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G009082P07LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G009082P07LogP1_exact : (q11EdgeS000G009082P07LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G009082P07LogP1 := by
  have hBridge1 : q11EdgeS000G009082P07LogP1 = N3.frac (9688314616674487194025) (1002165953932668706574761) := rfl
  have hBridge2 : q11EdgeS000G009082P07LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G009082P07LogY = N3.frac (-98429236595) (1001082391181) := rfl
  have hInt4 : (1001082391181 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1001082391181 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1002165953932668706574761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-98429236595 : Int) * (-98429236595 : Int) * (1002165953932668706574761 : Int) = (9688314616674487194025 : Int) * 1001082391181 * 1001082391181 := rfl
  have hBridge8 : (q11EdgeS000G009082P07LogY * q11EdgeS000G009082P07LogY) = N3.frac (9688314616674487194025) (1002165953932668706574761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G009082P07LogY ^ 2) = (q11EdgeS000G009082P07LogY * q11EdgeS000G009082P07LogY) := pow_two q11EdgeS000G009082P07LogY
  have hBridge10 : (q11EdgeS000G009082P07LogY ^ 2) = N3.frac (9688314616674487194025) (1002165953932668706574761) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1002165953932668706574761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1002165953932668706574761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (9688314616674487194025 : Int) * (1002165953932668706574761 : Int) = (9688314616674487194025 : Int) * 1 * 1002165953932668706574761 := rfl
  have hBridge15 : (q11EdgeS000G009082P07LogP0 * (q11EdgeS000G009082P07LogY ^ 2)) = N3.frac (9688314616674487194025) (1002165953932668706574761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1002165953932668706574761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1002165953932668706574761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (9688314616674487194025 : Int) * 1002165953932668706574761 = (9688314616674487194025 : Int) * 1002165953932668706574761 := rfl
  have hBridge19 : (q11EdgeS000G009082P07LogP0 * (q11EdgeS000G009082P07LogY ^ 2)) = q11EdgeS000G009082P07LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G009082P07LogY ^ 2) 0 q11EdgeS000G009082P07LogP0 q11EdgeS000G009082P07LogP1 q11EdgeS000G009082P07LogP0_exact hBridge19
theorem q11EdgeS000G009082P07LogP2_exact : (q11EdgeS000G009082P07LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G009082P07LogP2 := by
  have hBridge1 : q11EdgeS000G009082P07LogP2 = N3.frac (93863440111668515736809403713703717995700625) (1004336599221775856185416362848303632588882207121) := rfl
  have hBridge2 : q11EdgeS000G009082P07LogP1 = N3.frac (9688314616674487194025) (1002165953932668706574761) := rfl
  have hBridge3 : q11EdgeS000G009082P07LogY = N3.frac (-98429236595) (1001082391181) := rfl
  have hInt4 : (1001082391181 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1001082391181 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1002165953932668706574761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-98429236595 : Int) * (-98429236595 : Int) * (1002165953932668706574761 : Int) = (9688314616674487194025 : Int) * 1001082391181 * 1001082391181 := rfl
  have hBridge8 : (q11EdgeS000G009082P07LogY * q11EdgeS000G009082P07LogY) = N3.frac (9688314616674487194025) (1002165953932668706574761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G009082P07LogY ^ 2) = (q11EdgeS000G009082P07LogY * q11EdgeS000G009082P07LogY) := pow_two q11EdgeS000G009082P07LogY
  have hBridge10 : (q11EdgeS000G009082P07LogY ^ 2) = N3.frac (9688314616674487194025) (1002165953932668706574761) := hBridge9.trans hBridge8
  have hInt11 : (1002165953932668706574761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1002165953932668706574761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1004336599221775856185416362848303632588882207121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9688314616674487194025 : Int) * (9688314616674487194025 : Int) * (1004336599221775856185416362848303632588882207121 : Int) = (93863440111668515736809403713703717995700625 : Int) * 1002165953932668706574761 * 1002165953932668706574761 := rfl
  have hBridge15 : (q11EdgeS000G009082P07LogP1 * (q11EdgeS000G009082P07LogY ^ 2)) = N3.frac (93863440111668515736809403713703717995700625) (1004336599221775856185416362848303632588882207121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1004336599221775856185416362848303632588882207121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1004336599221775856185416362848303632588882207121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (93863440111668515736809403713703717995700625 : Int) * 1004336599221775856185416362848303632588882207121 = (93863440111668515736809403713703717995700625 : Int) * 1004336599221775856185416362848303632588882207121 := rfl
  have hBridge19 : (q11EdgeS000G009082P07LogP1 * (q11EdgeS000G009082P07LogY ^ 2)) = q11EdgeS000G009082P07LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G009082P07LogY ^ 2) 1 q11EdgeS000G009082P07LogP1 q11EdgeS000G009082P07LogP2 q11EdgeS000G009082P07LogP1_exact hBridge19
theorem q11EdgeS000G009082P07LogP3_exact : (q11EdgeS000G009082P07LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G009082P07LogP3 := by
  have hBridge1 : q11EdgeS000G009082P07LogP3 = N3.frac (909378538805228441502409485045977540668378025538965011570188765625) (1006511946028583376228316536891465492472738911732986393585385581673073081) := rfl
  have hBridge2 : q11EdgeS000G009082P07LogP2 = N3.frac (93863440111668515736809403713703717995700625) (1004336599221775856185416362848303632588882207121) := rfl
  have hBridge3 : q11EdgeS000G009082P07LogY = N3.frac (-98429236595) (1001082391181) := rfl
  have hInt4 : (1001082391181 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1001082391181 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1002165953932668706574761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-98429236595 : Int) * (-98429236595 : Int) * (1002165953932668706574761 : Int) = (9688314616674487194025 : Int) * 1001082391181 * 1001082391181 := rfl
  have hBridge8 : (q11EdgeS000G009082P07LogY * q11EdgeS000G009082P07LogY) = N3.frac (9688314616674487194025) (1002165953932668706574761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G009082P07LogY ^ 2) = (q11EdgeS000G009082P07LogY * q11EdgeS000G009082P07LogY) := pow_two q11EdgeS000G009082P07LogY
  have hBridge10 : (q11EdgeS000G009082P07LogY ^ 2) = N3.frac (9688314616674487194025) (1002165953932668706574761) := hBridge9.trans hBridge8
  have hInt11 : (1004336599221775856185416362848303632588882207121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1002165953932668706574761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1006511946028583376228316536891465492472738911732986393585385581673073081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (93863440111668515736809403713703717995700625 : Int) * (9688314616674487194025 : Int) * (1006511946028583376228316536891465492472738911732986393585385581673073081 : Int) = (909378538805228441502409485045977540668378025538965011570188765625 : Int) * 1004336599221775856185416362848303632588882207121 * 1002165953932668706574761 := rfl
  have hBridge15 : (q11EdgeS000G009082P07LogP2 * (q11EdgeS000G009082P07LogY ^ 2)) = N3.frac (909378538805228441502409485045977540668378025538965011570188765625) (1006511946028583376228316536891465492472738911732986393585385581673073081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1006511946028583376228316536891465492472738911732986393585385581673073081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1006511946028583376228316536891465492472738911732986393585385581673073081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (909378538805228441502409485045977540668378025538965011570188765625 : Int) * 1006511946028583376228316536891465492472738911732986393585385581673073081 = (909378538805228441502409485045977540668378025538965011570188765625 : Int) * 1006511946028583376228316536891465492472738911732986393585385581673073081 := rfl
  have hBridge19 : (q11EdgeS000G009082P07LogP2 * (q11EdgeS000G009082P07LogY ^ 2)) = q11EdgeS000G009082P07LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G009082P07LogY ^ 2) 2 q11EdgeS000G009082P07LogP2 q11EdgeS000G009082P07LogP3 q11EdgeS000G009082P07LogP2_exact hBridge19
theorem q11EdgeS000G009082P07LogP4_exact : (q11EdgeS000G009082P07LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G009082P07LogP4 := by
  have hBridge1 : q11EdgeS000G009082P07LogP4 = N3.frac (8810345389596782065971987920696061668110387823360960616601815226840314154865984625390625) (1008692004536362019332332896910804927755884542365548929664507555197305882192623380807700343108641) := rfl
  have hBridge2 : q11EdgeS000G009082P07LogP3 = N3.frac (909378538805228441502409485045977540668378025538965011570188765625) (1006511946028583376228316536891465492472738911732986393585385581673073081) := rfl
  have hBridge3 : q11EdgeS000G009082P07LogY = N3.frac (-98429236595) (1001082391181) := rfl
  have hInt4 : (1001082391181 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1001082391181 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1002165953932668706574761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-98429236595 : Int) * (-98429236595 : Int) * (1002165953932668706574761 : Int) = (9688314616674487194025 : Int) * 1001082391181 * 1001082391181 := rfl
  have hBridge8 : (q11EdgeS000G009082P07LogY * q11EdgeS000G009082P07LogY) = N3.frac (9688314616674487194025) (1002165953932668706574761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G009082P07LogY ^ 2) = (q11EdgeS000G009082P07LogY * q11EdgeS000G009082P07LogY) := pow_two q11EdgeS000G009082P07LogY
  have hBridge10 : (q11EdgeS000G009082P07LogY ^ 2) = N3.frac (9688314616674487194025) (1002165953932668706574761) := hBridge9.trans hBridge8
  have hInt11 : (1006511946028583376228316536891465492472738911732986393585385581673073081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1002165953932668706574761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1008692004536362019332332896910804927755884542365548929664507555197305882192623380807700343108641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (909378538805228441502409485045977540668378025538965011570188765625 : Int) * (9688314616674487194025 : Int) * (1008692004536362019332332896910804927755884542365548929664507555197305882192623380807700343108641 : Int) = (8810345389596782065971987920696061668110387823360960616601815226840314154865984625390625 : Int) * 1006511946028583376228316536891465492472738911732986393585385581673073081 * 1002165953932668706574761 := rfl
  have hBridge15 : (q11EdgeS000G009082P07LogP3 * (q11EdgeS000G009082P07LogY ^ 2)) = N3.frac (8810345389596782065971987920696061668110387823360960616601815226840314154865984625390625) (1008692004536362019332332896910804927755884542365548929664507555197305882192623380807700343108641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1008692004536362019332332896910804927755884542365548929664507555197305882192623380807700343108641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1008692004536362019332332896910804927755884542365548929664507555197305882192623380807700343108641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8810345389596782065971987920696061668110387823360960616601815226840314154865984625390625 : Int) * 1008692004536362019332332896910804927755884542365548929664507555197305882192623380807700343108641 = (8810345389596782065971987920696061668110387823360960616601815226840314154865984625390625 : Int) * 1008692004536362019332332896910804927755884542365548929664507555197305882192623380807700343108641 := rfl
  have hBridge19 : (q11EdgeS000G009082P07LogP3 * (q11EdgeS000G009082P07LogY ^ 2)) = q11EdgeS000G009082P07LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G009082P07LogY ^ 2) 3 q11EdgeS000G009082P07LogP3 q11EdgeS000G009082P07LogP4 q11EdgeS000G009082P07LogP3_exact hBridge19
theorem q11EdgeS000G009082P07LogP5_exact : (q11EdgeS000G009082P07LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G009082P07LogP5 := by
  have hBridge1 : q11EdgeS000G009082P07LogP5 = N3.frac (85357398015981183176543315780501991719672692309888557292557000385348663307692848728468324166773513425791015625) (1010876784950439033460423541083425453938075001307594688560739838994454696456073018760772141568075711119179875794011609801) := rfl
  have hBridge2 : q11EdgeS000G009082P07LogP4 = N3.frac (8810345389596782065971987920696061668110387823360960616601815226840314154865984625390625) (1008692004536362019332332896910804927755884542365548929664507555197305882192623380807700343108641) := rfl
  have hBridge3 : q11EdgeS000G009082P07LogY = N3.frac (-98429236595) (1001082391181) := rfl
  have hInt4 : (1001082391181 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1001082391181 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1002165953932668706574761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-98429236595 : Int) * (-98429236595 : Int) * (1002165953932668706574761 : Int) = (9688314616674487194025 : Int) * 1001082391181 * 1001082391181 := rfl
  have hBridge8 : (q11EdgeS000G009082P07LogY * q11EdgeS000G009082P07LogY) = N3.frac (9688314616674487194025) (1002165953932668706574761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G009082P07LogY ^ 2) = (q11EdgeS000G009082P07LogY * q11EdgeS000G009082P07LogY) := pow_two q11EdgeS000G009082P07LogY
  have hBridge10 : (q11EdgeS000G009082P07LogY ^ 2) = N3.frac (9688314616674487194025) (1002165953932668706574761) := hBridge9.trans hBridge8
  have hInt11 : (1008692004536362019332332896910804927755884542365548929664507555197305882192623380807700343108641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1002165953932668706574761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1010876784950439033460423541083425453938075001307594688560739838994454696456073018760772141568075711119179875794011609801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (8810345389596782065971987920696061668110387823360960616601815226840314154865984625390625 : Int) * (9688314616674487194025 : Int) * (1010876784950439033460423541083425453938075001307594688560739838994454696456073018760772141568075711119179875794011609801 : Int) = (85357398015981183176543315780501991719672692309888557292557000385348663307692848728468324166773513425791015625 : Int) * 1008692004536362019332332896910804927755884542365548929664507555197305882192623380807700343108641 * 1002165953932668706574761 := rfl
  have hBridge15 : (q11EdgeS000G009082P07LogP4 * (q11EdgeS000G009082P07LogY ^ 2)) = N3.frac (85357398015981183176543315780501991719672692309888557292557000385348663307692848728468324166773513425791015625) (1010876784950439033460423541083425453938075001307594688560739838994454696456073018760772141568075711119179875794011609801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1010876784950439033460423541083425453938075001307594688560739838994454696456073018760772141568075711119179875794011609801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1010876784950439033460423541083425453938075001307594688560739838994454696456073018760772141568075711119179875794011609801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (85357398015981183176543315780501991719672692309888557292557000385348663307692848728468324166773513425791015625 : Int) * 1010876784950439033460423541083425453938075001307594688560739838994454696456073018760772141568075711119179875794011609801 = (85357398015981183176543315780501991719672692309888557292557000385348663307692848728468324166773513425791015625 : Int) * 1010876784950439033460423541083425453938075001307594688560739838994454696456073018760772141568075711119179875794011609801 := rfl
  have hBridge19 : (q11EdgeS000G009082P07LogP4 * (q11EdgeS000G009082P07LogY ^ 2)) = q11EdgeS000G009082P07LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G009082P07LogY ^ 2) 4 q11EdgeS000G009082P07LogP4 q11EdgeS000G009082P07LogP5 q11EdgeS000G009082P07LogP4_exact hBridge19
theorem q11EdgeS000G009082P07LogP6_exact : (q11EdgeS000G009082P07LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G009082P07LogP6 := by
  have hBridge1 : q11EdgeS000G009082P07LogP6 = N3.frac (826969326839532370427352164981287131454476210842889929576147303615203309187268195210386905053401240788104491249424322194961181640625) (1013066297498245935262443045097828938135271287739439590130616611109916911418691933003576276309333570583011738062891346965895780606317494366832561) := rfl
  have hBridge2 : q11EdgeS000G009082P07LogP5 = N3.frac (85357398015981183176543315780501991719672692309888557292557000385348663307692848728468324166773513425791015625) (1010876784950439033460423541083425453938075001307594688560739838994454696456073018760772141568075711119179875794011609801) := rfl
  have hBridge3 : q11EdgeS000G009082P07LogY = N3.frac (-98429236595) (1001082391181) := rfl
  have hInt4 : (1001082391181 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1001082391181 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1002165953932668706574761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-98429236595 : Int) * (-98429236595 : Int) * (1002165953932668706574761 : Int) = (9688314616674487194025 : Int) * 1001082391181 * 1001082391181 := rfl
  have hBridge8 : (q11EdgeS000G009082P07LogY * q11EdgeS000G009082P07LogY) = N3.frac (9688314616674487194025) (1002165953932668706574761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G009082P07LogY ^ 2) = (q11EdgeS000G009082P07LogY * q11EdgeS000G009082P07LogY) := pow_two q11EdgeS000G009082P07LogY
  have hBridge10 : (q11EdgeS000G009082P07LogY ^ 2) = N3.frac (9688314616674487194025) (1002165953932668706574761) := hBridge9.trans hBridge8
  have hInt11 : (1010876784950439033460423541083425453938075001307594688560739838994454696456073018760772141568075711119179875794011609801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1002165953932668706574761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1013066297498245935262443045097828938135271287739439590130616611109916911418691933003576276309333570583011738062891346965895780606317494366832561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (85357398015981183176543315780501991719672692309888557292557000385348663307692848728468324166773513425791015625 : Int) * (9688314616674487194025 : Int) * (1013066297498245935262443045097828938135271287739439590130616611109916911418691933003576276309333570583011738062891346965895780606317494366832561 : Int) = (826969326839532370427352164981287131454476210842889929576147303615203309187268195210386905053401240788104491249424322194961181640625 : Int) * 1010876784950439033460423541083425453938075001307594688560739838994454696456073018760772141568075711119179875794011609801 * 1002165953932668706574761 := rfl
  have hBridge15 : (q11EdgeS000G009082P07LogP5 * (q11EdgeS000G009082P07LogY ^ 2)) = N3.frac (826969326839532370427352164981287131454476210842889929576147303615203309187268195210386905053401240788104491249424322194961181640625) (1013066297498245935262443045097828938135271287739439590130616611109916911418691933003576276309333570583011738062891346965895780606317494366832561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1013066297498245935262443045097828938135271287739439590130616611109916911418691933003576276309333570583011738062891346965895780606317494366832561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1013066297498245935262443045097828938135271287739439590130616611109916911418691933003576276309333570583011738062891346965895780606317494366832561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (826969326839532370427352164981287131454476210842889929576147303615203309187268195210386905053401240788104491249424322194961181640625 : Int) * 1013066297498245935262443045097828938135271287739439590130616611109916911418691933003576276309333570583011738062891346965895780606317494366832561 = (826969326839532370427352164981287131454476210842889929576147303615203309187268195210386905053401240788104491249424322194961181640625 : Int) * 1013066297498245935262443045097828938135271287739439590130616611109916911418691933003576276309333570583011738062891346965895780606317494366832561 := rfl
  have hBridge19 : (q11EdgeS000G009082P07LogP5 * (q11EdgeS000G009082P07LogY ^ 2)) = q11EdgeS000G009082P07LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G009082P07LogY ^ 2) 5 q11EdgeS000G009082P07LogP5 q11EdgeS000G009082P07LogP6 q11EdgeS000G009082P07LogP5_exact hBridge19
def q11EdgeS000G009082P07LogPositive : QI := ⟨((545208422131 : Rat) / 1099511627776), ((545208422133 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G009082P07LogPositive_exact : logPos q11EdgeS000G009082P07LogArgument q11EdgeS000G009082P07LogK = q11EdgeS000G009082P07LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G009082P07LogArgument q11EdgeS000G009082P07LogK q11EdgeS000G009082P07LogDown q11EdgeS000G009082P07LogUp q11EdgeS000G009082P07LogY q11EdgeS000G009082P07LogH0 q11EdgeS000G009082P07LogP6 q11EdgeS000G009082P07LogPositive
    q11EdgeS000G009082P07LogDown_exact q11EdgeS000G009082P07LogUp_exact q11EdgeS000G009082P07LogY_exact q11EdgeS000G009082P07LogH0_exact q11EdgeS000G009082P07LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G009082P07LogDown = N3.frac (451326577293) (549755813888) := rfl
  have hBridge5 : q11EdgeS000G009082P07LogUp = N3.frac (902653154587) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G009082P07LogY = N3.frac (-98429236595) (1001082391181) := rfl
  have hBridge7 : q11EdgeS000G009082P07LogH0 = N3.frac (702808250653058609544889895960118541784250810827532614654488405784232610486625205241381279367452175159027331556275522763868) (700537611970654250188073513970813839579085975906163119172592708423157104644058602001215094106676467805591653925250045592093) := rfl
  have hBridge8 : q11EdgeS000G009082P07LogP6 = N3.frac (826969326839532370427352164981287131454476210842889929576147303615203309187268195210386905053401240788104491249424322194961181640625) (1013066297498245935262443045097828938135271287739439590130616611109916911418691933003576276309333570583011738062891346965895780606317494366832561) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (451326577293 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 451326577292 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G009082P07LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1001082391181 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1001082391180 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-98429236595 : Int) * 1 < (0 : Int) * 1001082391181 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 98429236594 rfl
  have hBridge16 : q11EdgeS000G009082P07LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS000G009082P07LogY) = N3.frac (98429236595) (1001082391181) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-98429236595) (1001082391181))
  have hInt18 : (1001082391181 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (700537611970654250188073513970813839579085975906163119172592708423157104644058602001215094106676467805591653925250045592093 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (701295867703810086379277252333715528770439127318524728616332574787659234310302825176068398275821619487564656753945940274661729386531833 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-98429236595 : Int) * (702808250653058609544889895960118541784250810827532614654488405784232610486625205241381279367452175159027331556275522763868 : Int) * (701295867703810086379277252333715528770439127318524728616332574787659234310302825176068398275821619487564656753945940274661729386531833 : Int) = (-69176879584447969139295692842683442633528416503763795467905603471620598138102510409794352031462742091075282967824152987132071689349460 : Int) * 1001082391181 * 700537611970654250188073513970813839579085975906163119172592708423157104644058602001215094106676467805591653925250045592093 := rfl
  have hBridge22 : (q11EdgeS000G009082P07LogY * q11EdgeS000G009082P07LogH0) = N3.frac (-69176879584447969139295692842683442633528416503763795467905603471620598138102510409794352031462742091075282967824152987132071689349460) (701295867703810086379277252333715528770439127318524728616332574787659234310302825176068398275821619487564656753945940274661729386531833) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (701295867703810086379277252333715528770439127318524728616332574787659234310302825176068398275821619487564656753945940274661729386531833 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (701295867703810086379277252333715528770439127318524728616332574787659234310302825176068398275821619487564656753945940274661729386531833 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-69176879584447969139295692842683442633528416503763795467905603471620598138102510409794352031462742091075282967824152987132071689349460 : Int) * (701295867703810086379277252333715528770439127318524728616332574787659234310302825176068398275821619487564656753945940274661729386531833 : Int) = (-138353759168895938278591385685366885267056833007527590935811206943241196276205020819588704062925484182150565935648305974264143378698920 : Int) * 1 * 701295867703810086379277252333715528770439127318524728616332574787659234310302825176068398275821619487564656753945940274661729386531833 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS000G009082P07LogY * q11EdgeS000G009082P07LogH0)) = N3.frac (-138353759168895938278591385685366885267056833007527590935811206943241196276205020819588704062925484182150565935648305974264143378698920) (701295867703810086379277252333715528770439127318524728616332574787659234310302825176068398275821619487564656753945940274661729386531833) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1001082391181 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1013066297498245935262443045097828938135271287739439590130616611109916911418691933003576276309333570583011738062891346965895780606317494366832561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1014162831524426359025740210370357613460155499966331272968856245167874392105254283350415190112271612467798030996590102583212877307010883255621237742930044541 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (98429236595 : Int) * (826969326839532370427352164981287131454476210842889929576147303615203309187268195210386905053401240788104491249424322194961181640625 : Int) * (1014162831524426359025740210370357613460155499966331272968856245167874392105254283350415190112271612467798030996590102583212877307010883255621237742930044541 : Int) = (81397959528296215287955027506328584809561505428853917251793491016112145359020558348081818478991031838998901230771693766875343864545848388671875 : Int) * 1001082391181 * 1013066297498245935262443045097828938135271287739439590130616611109916911418691933003576276309333570583011738062891346965895780606317494366832561 := rfl
  have hBridge32 : ((-q11EdgeS000G009082P07LogY) * q11EdgeS000G009082P07LogP6) = N3.frac (81397959528296215287955027506328584809561505428853917251793491016112145359020558348081818478991031838998901230771693766875343864545848388671875) (1014162831524426359025740210370357613460155499966331272968856245167874392105254283350415190112271612467798030996590102583212877307010883255621237742930044541) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1001082391181 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1001082391181 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (1002165953932668706574761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-98429236595 : Int) * (-98429236595 : Int) * (1002165953932668706574761 : Int) = (9688314616674487194025 : Int) * 1001082391181 * 1001082391181 := rfl
  have hBridge37 : (q11EdgeS000G009082P07LogY * q11EdgeS000G009082P07LogY) = N3.frac (9688314616674487194025) (1002165953932668706574761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS000G009082P07LogY ^ 2) = (q11EdgeS000G009082P07LogY * q11EdgeS000G009082P07LogY) := pow_two q11EdgeS000G009082P07LogY
  have hBridge39 : (q11EdgeS000G009082P07LogY ^ 2) = N3.frac (9688314616674487194025) (1002165953932668706574761) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1002165953932668706574761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1002165953932668706574761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 1002165953932668706574761 - (9688314616674487194025 : Int) * 1) * (1002165953932668706574761 : Int) = (992477639315994219380736 : Int) * 1 * 1002165953932668706574761 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS000G009082P07LogY ^ 2)) = N3.frac (992477639315994219380736) (1002165953932668706574761) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (1014162831524426359025740210370357613460155499966331272968856245167874392105254283350415190112271612467798030996590102583212877307010883255621237742930044541 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (1002165953932668706574761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (1004358538586925290193495701267522825793767486148378472591997385417168480365931617726046889397794861679883603628041940516038851983239209519887981078187606016 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (992477639315994219380736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (81397959528296215287955027506328584809561505428853917251793491016112145359020558348081818478991031838998901230771693766875343864545848388671875 : Int) * 1002165953932668706574761 * (1004358538586925290193495701267522825793767486148378472591997385417168480365931617726046889397794861679883603628041940516038851983239209519887981078187606016 : Int) = (81397959528296215287955027506328584809561505428853917251793491016112145359020558348081818478991031838998901230771693766875343864545848388671875 : Int) * 1014162831524426359025740210370357613460155499966331272968856245167874392105254283350415190112271612467798030996590102583212877307010883255621237742930044541 * (992477639315994219380736 : Int) := rfl
  have hBridge50 : (((-q11EdgeS000G009082P07LogY) * q11EdgeS000G009082P07LogP6) / ((1 : Rat) - (q11EdgeS000G009082P07LogY ^ 2))) = N3.frac (81397959528296215287955027506328584809561505428853917251793491016112145359020558348081818478991031838998901230771693766875343864545848388671875) (1004358538586925290193495701267522825793767486148378472591997385417168480365931617726046889397794861679883603628041940516038851983239209519887981078187606016) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (1004358538586925290193495701267522825793767486148378472591997385417168480365931617726046889397794861679883603628041940516038851983239209519887981078187606016 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (502179269293462645096747850633761412896883743074189236295998692708584240182965808863023444698897430839941801814020970258019425991619604759943990539093803008 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (81397959528296215287955027506328584809561505428853917251793491016112145359020558348081818478991031838998901230771693766875343864545848388671875 : Int) * (502179269293462645096747850633761412896883743074189236295998692708584240182965808863023444698897430839941801814020970258019425991619604759943990539093803008 : Int) = (81397959528296215287955027506328584809561505428853917251793491016112145359020558348081818478991031838998901230771693766875343864545848388671875 : Int) * 1 * 1004358538586925290193495701267522825793767486148378472591997385417168480365931617726046889397794861679883603628041940516038851983239209519887981078187606016 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS000G009082P07LogY) * q11EdgeS000G009082P07LogP6) / ((1 : Rat) - (q11EdgeS000G009082P07LogY ^ 2)))) = N3.frac (81397959528296215287955027506328584809561505428853917251793491016112145359020558348081818478991031838998901230771693766875343864545848388671875) (502179269293462645096747850633761412896883743074189236295998692708584240182965808863023444698897430839941801814020970258019425991619604759943990539093803008) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS000G009082P07LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS000G009082P07LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS000G009082P07LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS000G009082P07LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((902653154587 : Int) * 549755813888 - (451326577293 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge71 : (q11EdgeS000G009082P07LogUp - q11EdgeS000G009082P07LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (902653154586 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (451326577293 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 549755813888 * (902653154586 : Int) = (1 : Int) * 1099511627776 * (451326577293 : Int) := rfl
  have hBridge77 : ((q11EdgeS000G009082P07LogUp - q11EdgeS000G009082P07LogDown) / q11EdgeS000G009082P07LogDown) = N3.frac (1) (902653154586) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (701295867703810086379277252333715528770439127318524728616332574787659234310302825176068398275821619487564656753945940274661729386531833 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (502179269293462645096747850633761412896883743074189236295998692708584240182965808863023444698897430839941801814020970258019425991619604759943990539093803008 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (38667803735596623672449584498799628793060048216712571194791899338560986494088367282452805241815102174675518739679614709867495801354709566515687271510222831616 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-138353759168895938278591385685366885267056833007527590935811206943241196276205020819588704062925484182150565935648305974264143378698920 : Int) * 502179269293462645096747850633761412896883743074189236295998692708584240182965808863023444698897430839941801814020970258019425991619604759943990539093803008 - (81397959528296215287955027506328584809561505428853917251793491016112145359020558348081818478991031838998901230771693766875343864545848388671875 : Int) * 701295867703810086379277252333715528770439127318524728616332574787659234310302825176068398275821619487564656753945940274661729386531833) * (38667803735596623672449584498799628793060048216712571194791899338560986494088367282452805241815102174675518739679614709867495801354709566515687271510222831616 : Int) = (-7628500682808458264349885512482493450164959998855798984984519518708143422128098733839213244249683367933206180660690449645088329305283430562197772269027290215 : Int) * 701295867703810086379277252333715528770439127318524728616332574787659234310302825176068398275821619487564656753945940274661729386531833 * 502179269293462645096747850633761412896883743074189236295998692708584240182965808863023444698897430839941801814020970258019425991619604759943990539093803008 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS000G009082P07LogY * q11EdgeS000G009082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS000G009082P07LogY) * q11EdgeS000G009082P07LogP6) / ((1 : Rat) - (q11EdgeS000G009082P07LogY ^ 2))))) = N3.frac (-7628500682808458264349885512482493450164959998855798984984519518708143422128098733839213244249683367933206180660690449645088329305283430562197772269027290215) (38667803735596623672449584498799628793060048216712571194791899338560986494088367282452805241815102174675518739679614709867495801354709566515687271510222831616) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS000G009082P07LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (38667803735596623672449584498799628793060048216712571194791899338560986494088367282452805241815102174675518739679614709867495801354709566515687271510222831616 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (18438245647238075100159446954154791256456398113590512845416974705963605162662681237436678524882842147195586557235534052785632992436747344262927661662208000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-7628500682808458264349885512482493450164959998855798984984519518708143422128098733839213244249683367933206180660690449645088329305283430562197772269027290215 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 38667803735596623672449584498799628793060048216712571194791899338560986494088367282452805241815102174675518739679614709867495801354709566515687271510222831616) * (18438245647238075100159446954154791256456398113590512845416974705963605162662681237436678524882842147195586557235534052785632992436747344262927661662208000000000000000000000 : Int) = (9142865397913771810023435389710651437427931310099267754651439639511423625146383734109058881529354215470692607253809696317180773367725994466631174913871030102465369800490861 : Int) * 38667803735596623672449584498799628793060048216712571194791899338560986494088367282452805241815102174675518739679614709867495801354709566515687271510222831616 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS000G009082P07LogY * q11EdgeS000G009082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS000G009082P07LogY) * q11EdgeS000G009082P07LogP6) / ((1 : Rat) - (q11EdgeS000G009082P07LogY ^ 2))))) + ((q11EdgeS000G009082P07LogK : Rat) * L2.lo)) = N3.frac (9142865397913771810023435389710651437427931310099267754651439639511423625146383734109058881529354215470692607253809696317180773367725994466631174913871030102465369800490861) (18438245647238075100159446954154791256456398113590512845416974705963605162662681237436678524882842147195586557235534052785632992436747344262927661662208000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (701295867703810086379277252333715528770439127318524728616332574787659234310302825176068398275821619487564656753945940274661729386531833 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (502179269293462645096747850633761412896883743074189236295998692708584240182965808863023444698897430839941801814020970258019425991619604759943990539093803008 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (38667803735596623672449584498799628793060048216712571194791899338560986494088367282452805241815102174675518739679614709867495801354709566515687271510222831616 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-138353759168895938278591385685366885267056833007527590935811206943241196276205020819588704062925484182150565935648305974264143378698920 : Int) * 502179269293462645096747850633761412896883743074189236295998692708584240182965808863023444698897430839941801814020970258019425991619604759943990539093803008 + (81397959528296215287955027506328584809561505428853917251793491016112145359020558348081818478991031838998901230771693766875343864545848388671875 : Int) * 701295867703810086379277252333715528770439127318524728616332574787659234310302825176068398275821619487564656753945940274661729386531833) * (38667803735596623672449584498799628793060048216712571194791899338560986494088367282452805241815102174675518739679614709867495801354709566515687271510222831616 : Int) = (-7628500682795922978582527895328148375928985396795126513148476015451367224511617463453924078264078767887441561757484618855549488465184627607057711617171821465 : Int) * 701295867703810086379277252333715528770439127318524728616332574787659234310302825176068398275821619487564656753945940274661729386531833 * 502179269293462645096747850633761412896883743074189236295998692708584240182965808863023444698897430839941801814020970258019425991619604759943990539093803008 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS000G009082P07LogY * q11EdgeS000G009082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS000G009082P07LogY) * q11EdgeS000G009082P07LogP6) / ((1 : Rat) - (q11EdgeS000G009082P07LogY ^ 2))))) = N3.frac (-7628500682795922978582527895328148375928985396795126513148476015451367224511617463453924078264078767887441561757484618855549488465184627607057711617171821465) (38667803735596623672449584498799628793060048216712571194791899338560986494088367282452805241815102174675518739679614709867495801354709566515687271510222831616) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (38667803735596623672449584498799628793060048216712571194791899338560986494088367282452805241815102174675518739679614709867495801354709566515687271510222831616 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (902653154586 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (4296422637288513741383287166533292088117783135190285688310211037617887388232040809161422804646122463852835415519957189985277311261634396279520807945580314624 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-7628500682795922978582527895328148375928985396795126513148476015451367224511617463453924078264078767887441561757484618855549488465184627607057711617171821465 : Int) * 902653154586 + (1 : Int) * 38667803735596623672449584498799628793060048216712571194791899338560986494088367282452805241815102174675518739679614709867495801354709566515687271510222831616) * (4296422637288513741383287166533292088117783135190285688310211037617887388232040809161422804646122463852835415519957189985277311261634396279520807945580314624 : Int) = (-847611186972565004033542614446880397956135091892023229333112692862498503479783715308008114572571526565344360561531718769520450489326068532848654194543344401 : Int) * 38667803735596623672449584498799628793060048216712571194791899338560986494088367282452805241815102174675518739679614709867495801354709566515687271510222831616 * 902653154586 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS000G009082P07LogY * q11EdgeS000G009082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS000G009082P07LogY) * q11EdgeS000G009082P07LogP6) / ((1 : Rat) - (q11EdgeS000G009082P07LogY ^ 2))))) + ((q11EdgeS000G009082P07LogUp - q11EdgeS000G009082P07LogDown) / q11EdgeS000G009082P07LogDown)) = N3.frac (-847611186972565004033542614446880397956135091892023229333112692862498503479783715308008114572571526565344360561531718769520450489326068532848654194543344401) (4296422637288513741383287166533292088117783135190285688310211037617887388232040809161422804646122463852835415519957189985277311261634396279520807945580314624) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS000G009082P07LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (4296422637288513741383287166533292088117783135190285688310211037617887388232040809161422804646122463852835415519957189985277311261634396279520807945580314624 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (2048693960804230566684382994906087917384044234843390316157441633995956129184742359715186502764760238577287395248392672531736999159638593806991962406912000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-847611186972565004033542614446880397956135091892023229333112692862498503479783715308008114572571526565344360561531718769520450489326068532848654194543344401 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 4296422637288513741383287166533292088117783135190285688310211037617887388232040809161422804646122463852835415519957189985277311261634396279520807945580314624) * (2048693960804230566684382994906087917384044234843390316157441633995956129184742359715186502764760238577287395248392672531736999159638593806991962406912000000000000000000000 : Int) = (1015873933104463980304979608355555988711095108411772469413669441755243435983012842398748517095124787638471056807637828993534940447844491175763441830341887934682694672444091 : Int) * 4296422637288513741383287166533292088117783135190285688310211037617887388232040809161422804646122463852835415519957189985277311261634396279520807945580314624 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS000G009082P07LogY * q11EdgeS000G009082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS000G009082P07LogY) * q11EdgeS000G009082P07LogP6) / ((1 : Rat) - (q11EdgeS000G009082P07LogY ^ 2))))) + ((q11EdgeS000G009082P07LogUp - q11EdgeS000G009082P07LogDown) / q11EdgeS000G009082P07LogDown)) + ((q11EdgeS000G009082P07LogK : Rat) * L2.hi)) = N3.frac (1015873933104463980304979608355555988711095108411772469413669441755243435983012842398748517095124787638471056807637828993534940447844491175763441830341887934682694672444091) (2048693960804230566684382994906087917384044234843390316157441633995956129184742359715186502764760238577287395248392672531736999159638593806991962406912000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (18438245647238075100159446954154791256456398113590512845416974705963605162662681237436678524882842147195586557235534052785632992436747344262927661662208000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (545208422131 : Int) * 18438245647238075100159446954154791256456398113590512845416974705963605162662681237436678524882842147195586557235534052785632992436747344262927661662208000000000000000000000 ≤ (9142865397913771810023435389710651437427931310099267754651439639511423625146383734109058881529354215470692607253809696317180773367725994466631174913871030102465369800490861 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2587433863077417659995647945471183545313701561597099339061188784197193709510438360903205071018877106345722130661035528304081212058566431131868515766346820007498941921755136 rfl
  have hInt115 : (9142865397913771810023435389710651437427931310099267754651439639511423625146383734109058881529354215470692607253809696317180773367725994466631174913871030102465369800490861 : Int) * 1099511627776 < ((545208422131 : Int)+1) * 18438245647238075100159446954154791256456398113590512845416974705963605162662681237436678524882842147195586557235534052785632992436747344262927661662208000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15850811784160657440163799008683607711142696551993413506355785921766411453152242876533473453863965040849864426574498524481551780378180913131059145895861179992501058078244863 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS000G009082P07LogY * q11EdgeS000G009082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS000G009082P07LogY) * q11EdgeS000G009082P07LogP6) / ((1 : Rat) - (q11EdgeS000G009082P07LogY ^ 2))))) + ((q11EdgeS000G009082P07LogK : Rat) * L2.lo))) = N3.frac (545208422131) 1099511627776 := root129_rdn_cert (545208422131 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (2048693960804230566684382994906087917384044234843390316157441633995956129184742359715186502764760238577287395248392672531736999159638593806991962406912000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((545208422133 : Int)-1) * 2048693960804230566684382994906087917384044234843390316157441633995956129184742359715186502764760238577287395248392672531736999159638593806991962406912000000000000000000000 < (1015873933104463980304979608355555988711095108411772469413669441755243435983012842398748517095124787638471056807637828993534940447844491175763441830341887934682694672444091 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1464523024771474602783548763416532489523047524759481648677841619313963561301336406048633042206897374360432265977423147109551214296775273312745579083560385357005627762671615 rfl
  have hInt119 : (1015873933104463980304979608355555988711095108411772469413669441755243435983012842398748517095124787638471056807637828993534940447844491175763441830341887934682694672444091 : Int) * 1099511627776 ≤ (545208422133 : Int) * 2048693960804230566684382994906087917384044234843390316157441633995956129184742359715186502764760238577287395248392672531736999159638593806991962406912000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 584170936032755963900834231489555427860996710083908667479600014681992567883405953666553460557862864216855129270969525422185784862863320494246383323351614642994372237328384 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS000G009082P07LogY * q11EdgeS000G009082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS000G009082P07LogY) * q11EdgeS000G009082P07LogP6) / ((1 : Rat) - (q11EdgeS000G009082P07LogY ^ 2))))) + ((q11EdgeS000G009082P07LogUp - q11EdgeS000G009082P07LogDown) / q11EdgeS000G009082P07LogDown)) + ((q11EdgeS000G009082P07LogK : Rat) * L2.hi))) = N3.frac (545208422133) 1099511627776 := root129_rup_cert (545208422133 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS000G009082P07LogPositive.lo = N3.frac (545208422131) (1099511627776) := rfl
  have hBridge122 : q11EdgeS000G009082P07LogPositive.hi = N3.frac (545208422133) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (545208422131 : Int) * 1099511627776 = (545208422131 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS000G009082P07LogY * q11EdgeS000G009082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS000G009082P07LogY) * q11EdgeS000G009082P07LogP6) / ((1 : Rat) - (q11EdgeS000G009082P07LogY ^ 2))))) + ((q11EdgeS000G009082P07LogK : Rat) * L2.lo))) = q11EdgeS000G009082P07LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (545208422133 : Int) * 1099511627776 = (545208422133 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS000G009082P07LogY * q11EdgeS000G009082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS000G009082P07LogY) * q11EdgeS000G009082P07LogP6) / ((1 : Rat) - (q11EdgeS000G009082P07LogY ^ 2))))) + ((q11EdgeS000G009082P07LogUp - q11EdgeS000G009082P07LogDown) / q11EdgeS000G009082P07LogDown)) + ((q11EdgeS000G009082P07LogK : Rat) * L2.hi))) = q11EdgeS000G009082P07LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS000G009082P07LogValue : QI := ⟨((545208422131 : Rat) / 1099511627776), ((545208422133 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G009082P07LogValue_exact : logI q11EdgeS000G009082P07LogArgument = q11EdgeS000G009082P07LogValue := by
  refine q11LogI082_exact q11EdgeS000G009082P07LogArgument q11EdgeS000G009082P07LogK q11EdgeS000G009082P07LogPositive q11EdgeS000G009082P07LogValue q11EdgeS000G009082P07LogK_exact q11EdgeS000G009082P07LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G009082P07LogArgument = N3.frac (40090109339226243788829479924575312460089) (24416655031518190293025511460336844140625) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (24416655031518190293025511460336844140625 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 24416655031518190293025511460336844140624 rfl
  have hInt7 : (0 : Int) * 24416655031518190293025511460336844140625 < (40090109339226243788829479924575312460089 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 40090109339226243788829479924575312460088 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G009082P07LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G009082P07LogPositive.lo = N3.frac (545208422131) (1099511627776) := rfl
  have hBridge10 : q11EdgeS000G009082P07LogPositive.hi = N3.frac (545208422133) (1099511627776) := rfl
  have hBridge11 : q11EdgeS000G009082P07LogValue.lo = N3.frac (545208422131) (1099511627776) := rfl
  have hBridge12 : q11EdgeS000G009082P07LogValue.hi = N3.frac (545208422133) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (545208422131 : Int) * 1099511627776 = (545208422131 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS000G009082P07LogPositive.lo = q11EdgeS000G009082P07LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (545208422133 : Int) * 1099511627776 = (545208422133 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS000G009082P07LogPositive.hi = q11EdgeS000G009082P07LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G009082P07AtanMagnitude : Rat := ((200208171093021930283 : Rat) / 2607214378125000000)
def q11EdgeS000G009082P07AtanReduced : Rat := ((2607214378125000000 : Rat) / 200208171093021930283)
def q11EdgeS000G009082P07AtanRatio : Rat := ((2607214378125000000 : Rat) / 200208171093021930283)
def q11EdgeS000G009082P07AtanDown : Rat := ((14318409229 : Rat) / 1099511627776)
def q11EdgeS000G009082P07AtanUp : Rat := ((7159204615 : Rat) / 549755813888)
def q11EdgeS000G009082P07AtanIndex : Nat := 0
theorem q11EdgeS000G009082P07AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G009082P07AtanArgument = q11EdgeS000G009082P07AtanMagnitude := by
  have hBridge1 : q11EdgeS000G009082P07AtanArgument = N3.frac (200208171093021930283) (2607214378125000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (2607214378125000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2607214378124999999 rfl
  have hInt5 : (0 : Int) * 2607214378125000000 ≤ (200208171093021930283 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 200208171093021930283 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G009082P07AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G009082P07AtanMagnitude = N3.frac (200208171093021930283) (2607214378125000000) := rfl
  have hInt8 : (2607214378125000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (2607214378125000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (200208171093021930283 : Int) * 2607214378125000000 = (200208171093021930283 : Int) * 2607214378125000000 := rfl
  have hBridge11 : q11EdgeS000G009082P07AtanArgument = q11EdgeS000G009082P07AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G009082P07AtanReduced_exact : q11AtanPArg082 q11EdgeS000G009082P07AtanMagnitude = q11EdgeS000G009082P07AtanReduced := by
  have hBridge1 : q11EdgeS000G009082P07AtanMagnitude = N3.frac (200208171093021930283) (2607214378125000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (2607214378125000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2607214378124999999 rfl
  have hInt5 : (1 : Int) * 2607214378125000000 < (200208171093021930283 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 197600956714896930282 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G009082P07AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (2607214378125000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (200208171093021930283 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (200208171093021930283 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 2607214378125000000 * (200208171093021930283 : Int) = (2607214378125000000 : Int) * 1 * (200208171093021930283 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G009082P07AtanMagnitude) = N3.frac (2607214378125000000) (200208171093021930283) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G009082P07AtanReduced = N3.frac (2607214378125000000) (200208171093021930283) := rfl
  have hInt14 : (200208171093021930283 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (200208171093021930283 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2607214378125000000 : Int) * 200208171093021930283 = (2607214378125000000 : Int) * 200208171093021930283 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G009082P07AtanMagnitude) = q11EdgeS000G009082P07AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G009082P07AtanIndex_exact : atIdx q11EdgeS000G009082P07AtanReduced = q11EdgeS000G009082P07AtanIndex := by
  have hBridge1 : q11EdgeS000G009082P07AtanReduced = N3.frac (2607214378125000000) (200208171093021930283) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (200208171093021930283 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 200208171093021930282 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (2607214378125000000 : Int) * 8 < (1 : Int) * 200208171093021930283 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 179350456068021930282 rfl
  have hBridge13 : q11EdgeS000G009082P07AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS000G009082P07AtanIndex]
theorem q11EdgeS000G009082P07AtanRatio_exact : (q11EdgeS000G009082P07AtanReduced - (q11EdgeS000G009082P07AtanIndex : Rat) / 4) / (1 + q11EdgeS000G009082P07AtanReduced * ((q11EdgeS000G009082P07AtanIndex : Rat) / 4)) = q11EdgeS000G009082P07AtanRatio := by
  have hBridge1 : q11EdgeS000G009082P07AtanReduced = N3.frac (2607214378125000000) (200208171093021930283) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS000G009082P07AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS000G009082P07AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS000G009082P07AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G009082P07AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (200208171093021930283 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (200208171093021930283 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((2607214378125000000 : Int) * 1 - (0 : Int) * 200208171093021930283) * (200208171093021930283 : Int) = (2607214378125000000 : Int) * 200208171093021930283 * 1 := rfl
  have hBridge16 : (q11EdgeS000G009082P07AtanReduced - ((q11EdgeS000G009082P07AtanIndex : Rat) / (4 : Rat))) = N3.frac (2607214378125000000) (200208171093021930283) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (200208171093021930283 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2607214378125000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 200208171093021930283 * 1 := rfl
  have hBridge22 : (q11EdgeS000G009082P07AtanReduced * ((q11EdgeS000G009082P07AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G009082P07AtanReduced * ((q11EdgeS000G009082P07AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (200208171093021930283 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (200208171093021930283 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (2607214378125000000 : Int) * 1 * (200208171093021930283 : Int) = (2607214378125000000 : Int) * 200208171093021930283 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G009082P07AtanReduced - ((q11EdgeS000G009082P07AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G009082P07AtanReduced * ((q11EdgeS000G009082P07AtanIndex : Rat) / (4 : Rat))))) = N3.frac (2607214378125000000) (200208171093021930283) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G009082P07AtanRatio = N3.frac (2607214378125000000) (200208171093021930283) := rfl
  have hInt35 : (200208171093021930283 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (200208171093021930283 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (2607214378125000000 : Int) * 200208171093021930283 = (2607214378125000000 : Int) * 200208171093021930283 := rfl
  have hBridge38 : ((q11EdgeS000G009082P07AtanReduced - ((q11EdgeS000G009082P07AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G009082P07AtanReduced * ((q11EdgeS000G009082P07AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G009082P07AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G009082P07AtanDown_exact : rdn q11EdgeS000G009082P07AtanRatio = q11EdgeS000G009082P07AtanDown := by
  have hBridge1 : q11EdgeS000G009082P07AtanRatio = N3.frac (2607214378125000000) (200208171093021930283) := rfl
  have hInt2 : 0 < (200208171093021930283 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (14318409229 : Int) * 200208171093021930283 ≤ (2607214378125000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 153674092736498218193 rfl
  have hInt4 : (2607214378125000000 : Int) * 1099511627776 < ((14318409229 : Int)+1) * 200208171093021930283 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 46534078356523712089 rfl
  have hBridge5 : (rdn q11EdgeS000G009082P07AtanRatio) = N3.frac (14318409229) 1099511627776 := root129_rdn_cert (14318409229 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G009082P07AtanDown = N3.frac (14318409229) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (14318409229 : Int) * 1099511627776 = (14318409229 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G009082P07AtanRatio) = q11EdgeS000G009082P07AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G009082P07AtanUp_exact : rup q11EdgeS000G009082P07AtanRatio = q11EdgeS000G009082P07AtanUp := by
  have hBridge1 : q11EdgeS000G009082P07AtanRatio = N3.frac (2607214378125000000) (200208171093021930283) := rfl
  have hInt2 : 0 < (200208171093021930283 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((14318409230 : Int)-1) * 200208171093021930283 < (2607214378125000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 153674092736498218192 rfl
  have hInt4 : (2607214378125000000 : Int) * 1099511627776 ≤ (14318409230 : Int) * 200208171093021930283 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 46534078356523712090 rfl
  have hBridge5 : (rup q11EdgeS000G009082P07AtanRatio) = N3.frac (14318409230) 1099511627776 := root129_rup_cert (14318409230 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G009082P07AtanUp = N3.frac (7159204615) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (14318409230 : Int) * 549755813888 = (7159204615 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G009082P07AtanRatio) = q11EdgeS000G009082P07AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G009082P07AtanH0 : Rat := ((8946990089146987819949835672399402734104344903234759888921903808528284308277818194050530952444612528599860756017664726949293 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS000G009082P07AtanH1 : Rat := ((2466814029141278502064417877917682799096743555428894694952762049120890510430520255609795899935271067 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS000G009082P07AtanH2 : Rat := ((1224276717388391883227340726339518891954629836499389957229890897167417843293 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS000G009082P07AtanH3 : Rat := ((144669580281851692722797721353341347304631917624495 : Rat) / (693 * 2 ^ 160))
def q11EdgeS000G009082P07AtanH4 : Rat := ((13296338864175278910397967 : Rat) / (99 * 2 ^ 80))
def q11EdgeS000G009082P07AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G009082P07AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G009082P07AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G009082P07AtanP1 : Rat := ((205016842849112374441 : Rat) / (1 * 2 ^ 80))
def q11EdgeS000G009082P07AtanP2 : Rat := ((42031905851817639743022495072832990062481 : Rat) / (1 * 2 ^ 160))
def q11EdgeS000G009082P07AtanP3 : Rat := ((8617248636670783840125602252718939469396680729592998857448121 : Rat) / (1 * 2 ^ 240))
def q11EdgeS000G009082P07AtanP4 : Rat := ((1766681109536061947599183228902225144086180369534180799092321461631456100283875361 : Rat) / (1 * 2 ^ 320))
def q11EdgeS000G009082P07AtanP5 : Rat := ((362199383398250297411379995611306716658937285127680721196315287939577151398584797002125583924006048201 : Rat) / (1 * 2 ^ 400))
def q11EdgeS000G009082P07AtanP6 : Rat := ((74256974066204482759196327122015266390848918761932516782422235400035386637536703912150135493064521080855194930796206430641 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS000G009082P07AtanH6_exact : hsum (-q11EdgeS000G009082P07AtanDown ^ 2) 6 0 = q11EdgeS000G009082P07AtanH6 := by
  have hBridge1 : q11EdgeS000G009082P07AtanDown = N3.frac (14318409229) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (14318409229 : Int) * (14318409229 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (205016842849112374441 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G009082P07AtanDown * q11EdgeS000G009082P07AtanDown) = N3.frac (205016842849112374441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G009082P07AtanDown ^ 2) = (q11EdgeS000G009082P07AtanDown * q11EdgeS000G009082P07AtanDown) := pow_two q11EdgeS000G009082P07AtanDown
  have hBridge8 : (q11EdgeS000G009082P07AtanDown ^ 2) = N3.frac (205016842849112374441) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G009082P07AtanDown ^ 2)) = N3.frac (-205016842849112374441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (205016842849112374441) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G009082P07AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G009082P07AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G009082P07AtanH5_exact : hsum (-q11EdgeS000G009082P07AtanDown ^ 2) 5 1 = q11EdgeS000G009082P07AtanH5 := by
  have hBridge1 : q11EdgeS000G009082P07AtanDown = N3.frac (14318409229) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (14318409229 : Int) * (14318409229 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (205016842849112374441 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G009082P07AtanDown * q11EdgeS000G009082P07AtanDown) = N3.frac (205016842849112374441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G009082P07AtanDown ^ 2) = (q11EdgeS000G009082P07AtanDown * q11EdgeS000G009082P07AtanDown) := pow_two q11EdgeS000G009082P07AtanDown
  have hBridge8 : (q11EdgeS000G009082P07AtanDown ^ 2) = N3.frac (205016842849112374441) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G009082P07AtanDown ^ 2)) = N3.frac (-205016842849112374441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (205016842849112374441) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G009082P07AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G009082P07AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-205016842849112374441 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G009082P07AtanDown ^ 2)) * q11EdgeS000G009082P07AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G009082P07AtanDown ^ 2)) * q11EdgeS000G009082P07AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G009082P07AtanDown ^ 2)) * q11EdgeS000G009082P07AtanH6)) = q11EdgeS000G009082P07AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G009082P07AtanDown ^ 2) 5 0 q11EdgeS000G009082P07AtanH6 q11EdgeS000G009082P07AtanH5 q11EdgeS000G009082P07AtanH6_exact hBridge33
private theorem root158SharedFracBridge_6837743af7f8d88b : q11EdgeS000G009082P07AtanH4 = N3.frac (13296338864175278910397967) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G009082P07AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G009082P07AtanH4_exact : hsum (-q11EdgeS000G009082P07AtanDown ^ 2) 4 2 = q11EdgeS000G009082P07AtanH4 := by
  have hBridge1 : q11EdgeS000G009082P07AtanDown = N3.frac (14318409229) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (14318409229 : Int) * (14318409229 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (205016842849112374441 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G009082P07AtanDown * q11EdgeS000G009082P07AtanDown) = N3.frac (205016842849112374441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G009082P07AtanDown ^ 2) = (q11EdgeS000G009082P07AtanDown * q11EdgeS000G009082P07AtanDown) := pow_two q11EdgeS000G009082P07AtanDown
  have hBridge8 : (q11EdgeS000G009082P07AtanDown ^ 2) = N3.frac (205016842849112374441) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G009082P07AtanDown ^ 2)) = N3.frac (-205016842849112374441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (205016842849112374441) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G009082P07AtanH4 = N3.frac (13296338864175278910397967) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_6837743af7f8d88b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G009082P07AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-205016842849112374441 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-205016842849112374441 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G009082P07AtanDown ^ 2)) * q11EdgeS000G009082P07AtanH5) = N3.frac (-205016842849112374441) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-205016842849112374441 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13296338864175278910397967 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G009082P07AtanDown ^ 2)) * q11EdgeS000G009082P07AtanH5)) = N3.frac (13296338864175278910397967) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13296338864175278910397967 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13296338864175278910397967 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G009082P07AtanDown ^ 2)) * q11EdgeS000G009082P07AtanH5)) = q11EdgeS000G009082P07AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G009082P07AtanDown ^ 2) 4 1 q11EdgeS000G009082P07AtanH5 q11EdgeS000G009082P07AtanH4 q11EdgeS000G009082P07AtanH5_exact hBridge33
private theorem root158SharedFracBridge_8c8a2a42a2a8098d : q11EdgeS000G009082P07AtanH3 = N3.frac (144669580281851692722797721353341347304631917624495) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G009082P07AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G009082P07AtanH3_exact : hsum (-q11EdgeS000G009082P07AtanDown ^ 2) 3 3 = q11EdgeS000G009082P07AtanH3 := by
  have hBridge1 : q11EdgeS000G009082P07AtanDown = N3.frac (14318409229) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (14318409229 : Int) * (14318409229 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (205016842849112374441 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G009082P07AtanDown * q11EdgeS000G009082P07AtanDown) = N3.frac (205016842849112374441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G009082P07AtanDown ^ 2) = (q11EdgeS000G009082P07AtanDown * q11EdgeS000G009082P07AtanDown) := pow_two q11EdgeS000G009082P07AtanDown
  have hBridge8 : (q11EdgeS000G009082P07AtanDown ^ 2) = N3.frac (205016842849112374441) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G009082P07AtanDown ^ 2)) = N3.frac (-205016842849112374441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (205016842849112374441) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G009082P07AtanH3 = N3.frac (144669580281851692722797721353341347304631917624495) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_8c8a2a42a2a8098d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G009082P07AtanH4 = N3.frac (13296338864175278910397967) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_6837743af7f8d88b
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-205016842849112374441 : Int) * (13296338864175278910397967 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-2725973415385168481011012224381663043629161447 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G009082P07AtanDown ^ 2)) * q11EdgeS000G009082P07AtanH4) = N3.frac (-2725973415385168481011012224381663043629161447) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-2725973415385168481011012224381663043629161447 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144669580281851692722797721353341347304631917624495 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G009082P07AtanDown ^ 2)) * q11EdgeS000G009082P07AtanH4)) = N3.frac (144669580281851692722797721353341347304631917624495) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144669580281851692722797721353341347304631917624495 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144669580281851692722797721353341347304631917624495 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G009082P07AtanDown ^ 2)) * q11EdgeS000G009082P07AtanH4)) = q11EdgeS000G009082P07AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G009082P07AtanDown ^ 2) 3 2 q11EdgeS000G009082P07AtanH4 q11EdgeS000G009082P07AtanH3 q11EdgeS000G009082P07AtanH4_exact hBridge33
private theorem root158SharedFracBridge_6de237a658f3eb74 : q11EdgeS000G009082P07AtanH2 = N3.frac (1224276717388391883227340726339518891954629836499389957229890897167417843293) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G009082P07AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G009082P07AtanH2_exact : hsum (-q11EdgeS000G009082P07AtanDown ^ 2) 2 4 = q11EdgeS000G009082P07AtanH2 := by
  have hBridge1 : q11EdgeS000G009082P07AtanDown = N3.frac (14318409229) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (14318409229 : Int) * (14318409229 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (205016842849112374441 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G009082P07AtanDown * q11EdgeS000G009082P07AtanDown) = N3.frac (205016842849112374441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G009082P07AtanDown ^ 2) = (q11EdgeS000G009082P07AtanDown * q11EdgeS000G009082P07AtanDown) := pow_two q11EdgeS000G009082P07AtanDown
  have hBridge8 : (q11EdgeS000G009082P07AtanDown ^ 2) = N3.frac (205016842849112374441) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G009082P07AtanDown ^ 2)) = N3.frac (-205016842849112374441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (205016842849112374441) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G009082P07AtanH2 = N3.frac (1224276717388391883227340726339518891954629836499389957229890897167417843293) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_6de237a658f3eb74
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G009082P07AtanH3 = N3.frac (144669580281851692722797721353341347304631917624495) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_8c8a2a42a2a8098d
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-205016842849112374441 : Int) * (144669580281851692722797721353341347304631917624495 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-29659700605691434776888335064727902763300807082796149676440065673532295 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G009082P07AtanDown ^ 2)) * q11EdgeS000G009082P07AtanH3) = N3.frac (-29659700605691434776888335064727902763300807082796149676440065673532295) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-29659700605691434776888335064727902763300807082796149676440065673532295 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1224276717388391883227340726339518891954629836499389957229890897167417843293 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G009082P07AtanDown ^ 2)) * q11EdgeS000G009082P07AtanH3)) = N3.frac (1224276717388391883227340726339518891954629836499389957229890897167417843293) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1224276717388391883227340726339518891954629836499389957229890897167417843293 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1224276717388391883227340726339518891954629836499389957229890897167417843293 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G009082P07AtanDown ^ 2)) * q11EdgeS000G009082P07AtanH3)) = q11EdgeS000G009082P07AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G009082P07AtanDown ^ 2) 2 3 q11EdgeS000G009082P07AtanH3 q11EdgeS000G009082P07AtanH2 q11EdgeS000G009082P07AtanH3_exact hBridge33
private theorem root158SharedFracBridge_dcb6c27c05697510 : q11EdgeS000G009082P07AtanH1 = N3.frac (2466814029141278502064417877917682799096743555428894694952762049120890510430520255609795899935271067) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G009082P07AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G009082P07AtanH1_exact : hsum (-q11EdgeS000G009082P07AtanDown ^ 2) 1 5 = q11EdgeS000G009082P07AtanH1 := by
  have hBridge1 : q11EdgeS000G009082P07AtanDown = N3.frac (14318409229) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (14318409229 : Int) * (14318409229 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (205016842849112374441 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G009082P07AtanDown * q11EdgeS000G009082P07AtanDown) = N3.frac (205016842849112374441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G009082P07AtanDown ^ 2) = (q11EdgeS000G009082P07AtanDown * q11EdgeS000G009082P07AtanDown) := pow_two q11EdgeS000G009082P07AtanDown
  have hBridge8 : (q11EdgeS000G009082P07AtanDown ^ 2) = N3.frac (205016842849112374441) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G009082P07AtanDown ^ 2)) = N3.frac (-205016842849112374441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (205016842849112374441) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G009082P07AtanH1 = N3.frac (2466814029141278502064417877917682799096743555428894694952762049120890510430520255609795899935271067) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_dcb6c27c05697510
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G009082P07AtanH2 = N3.frac (1224276717388391883227340726339518891954629836499389957229890897167417843293) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_6de237a658f3eb74
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-205016842849112374441 : Int) * (1224276717388391883227340726339518891954629836499389957229890897167417843293 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-250997347372643101832192708149893269380167893039254336071007913773272846119579666725310476474213 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G009082P07AtanDown ^ 2)) * q11EdgeS000G009082P07AtanH2) = N3.frac (-250997347372643101832192708149893269380167893039254336071007913773272846119579666725310476474213) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-250997347372643101832192708149893269380167893039254336071007913773272846119579666725310476474213 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2466814029141278502064417877917682799096743555428894694952762049120890510430520255609795899935271067 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G009082P07AtanDown ^ 2)) * q11EdgeS000G009082P07AtanH2)) = N3.frac (2466814029141278502064417877917682799096743555428894694952762049120890510430520255609795899935271067) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2466814029141278502064417877917682799096743555428894694952762049120890510430520255609795899935271067 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2466814029141278502064417877917682799096743555428894694952762049120890510430520255609795899935271067 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G009082P07AtanDown ^ 2)) * q11EdgeS000G009082P07AtanH2)) = q11EdgeS000G009082P07AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G009082P07AtanDown ^ 2) 1 4 q11EdgeS000G009082P07AtanH2 q11EdgeS000G009082P07AtanH1 q11EdgeS000G009082P07AtanH2_exact hBridge33
private theorem root158SharedFracBridge_fa0039548a678847 : q11EdgeS000G009082P07AtanH0 = N3.frac (8946990089146987819949835672399402734104344903234759888921903808528284308277818194050530952444612528599860756017664726949293) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G009082P07AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G009082P07AtanH0_exact : hsum (-q11EdgeS000G009082P07AtanDown ^ 2) 0 6 = q11EdgeS000G009082P07AtanH0 := by
  have hBridge1 : q11EdgeS000G009082P07AtanDown = N3.frac (14318409229) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (14318409229 : Int) * (14318409229 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (205016842849112374441 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G009082P07AtanDown * q11EdgeS000G009082P07AtanDown) = N3.frac (205016842849112374441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G009082P07AtanDown ^ 2) = (q11EdgeS000G009082P07AtanDown * q11EdgeS000G009082P07AtanDown) := pow_two q11EdgeS000G009082P07AtanDown
  have hBridge8 : (q11EdgeS000G009082P07AtanDown ^ 2) = N3.frac (205016842849112374441) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G009082P07AtanDown ^ 2)) = N3.frac (-205016842849112374441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (205016842849112374441) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G009082P07AtanH0 = N3.frac (8946990089146987819949835672399402734104344903234759888921903808528284308277818194050530952444612528599860756017664726949293) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_fa0039548a678847
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G009082P07AtanH1 = N3.frac (2466814029141278502064417877917682799096743555428894694952762049120890510430520255609795899935271067) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_dcb6c27c05697510
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-205016842849112374441 : Int) * (2466814029141278502064417877917682799096743555428894694952762049120890510430520255609795899935271067 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-505738424150443207924258591033410448085668918499583036330861885059702010536545341190196671065057325543734867905337598547 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G009082P07AtanDown ^ 2)) * q11EdgeS000G009082P07AtanH1) = N3.frac (-505738424150443207924258591033410448085668918499583036330861885059702010536545341190196671065057325543734867905337598547) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-505738424150443207924258591033410448085668918499583036330861885059702010536545341190196671065057325543734867905337598547 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8946990089146987819949835672399402734104344903234759888921903808528284308277818194050530952444612528599860756017664726949293 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G009082P07AtanDown ^ 2)) * q11EdgeS000G009082P07AtanH1)) = N3.frac (8946990089146987819949835672399402734104344903234759888921903808528284308277818194050530952444612528599860756017664726949293) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8946990089146987819949835672399402734104344903234759888921903808528284308277818194050530952444612528599860756017664726949293 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8946990089146987819949835672399402734104344903234759888921903808528284308277818194050530952444612528599860756017664726949293 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G009082P07AtanDown ^ 2)) * q11EdgeS000G009082P07AtanH1)) = q11EdgeS000G009082P07AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G009082P07AtanDown ^ 2) 0 5 q11EdgeS000G009082P07AtanH1 q11EdgeS000G009082P07AtanH0 q11EdgeS000G009082P07AtanH1_exact hBridge33
theorem q11EdgeS000G009082P07AtanP0_exact : (q11EdgeS000G009082P07AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G009082P07AtanP0 := by
  have hBridge1 : q11EdgeS000G009082P07AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G009082P07AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_b6c625d539d719a6 : q11EdgeS000G009082P07AtanP1 = N3.frac (205016842849112374441) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G009082P07AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G009082P07AtanP1_exact : (q11EdgeS000G009082P07AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G009082P07AtanP1 := by
  have hBridge1 : q11EdgeS000G009082P07AtanP1 = N3.frac (205016842849112374441) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_b6c625d539d719a6
  have hBridge2 : q11EdgeS000G009082P07AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G009082P07AtanDown = N3.frac (14318409229) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (14318409229 : Int) * (14318409229 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (205016842849112374441 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G009082P07AtanDown * q11EdgeS000G009082P07AtanDown) = N3.frac (205016842849112374441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G009082P07AtanDown ^ 2) = (q11EdgeS000G009082P07AtanDown * q11EdgeS000G009082P07AtanDown) := pow_two q11EdgeS000G009082P07AtanDown
  have hBridge10 : (q11EdgeS000G009082P07AtanDown ^ 2) = N3.frac (205016842849112374441) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (205016842849112374441 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (205016842849112374441 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G009082P07AtanP0 * (q11EdgeS000G009082P07AtanDown ^ 2)) = N3.frac (205016842849112374441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (205016842849112374441 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (205016842849112374441 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G009082P07AtanP0 * (q11EdgeS000G009082P07AtanDown ^ 2)) = q11EdgeS000G009082P07AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G009082P07AtanDown ^ 2) 0 q11EdgeS000G009082P07AtanP0 q11EdgeS000G009082P07AtanP1 q11EdgeS000G009082P07AtanP0_exact hBridge19
private theorem root158SharedFracBridge_fd6f8d139bb18df9 : q11EdgeS000G009082P07AtanP2 = N3.frac (42031905851817639743022495072832990062481) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G009082P07AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G009082P07AtanP2_exact : (q11EdgeS000G009082P07AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G009082P07AtanP2 := by
  have hBridge1 : q11EdgeS000G009082P07AtanP2 = N3.frac (42031905851817639743022495072832990062481) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_fd6f8d139bb18df9
  have hBridge2 : q11EdgeS000G009082P07AtanP1 = N3.frac (205016842849112374441) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_b6c625d539d719a6
  have hBridge3 : q11EdgeS000G009082P07AtanDown = N3.frac (14318409229) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (14318409229 : Int) * (14318409229 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (205016842849112374441 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G009082P07AtanDown * q11EdgeS000G009082P07AtanDown) = N3.frac (205016842849112374441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G009082P07AtanDown ^ 2) = (q11EdgeS000G009082P07AtanDown * q11EdgeS000G009082P07AtanDown) := pow_two q11EdgeS000G009082P07AtanDown
  have hBridge10 : (q11EdgeS000G009082P07AtanDown ^ 2) = N3.frac (205016842849112374441) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (205016842849112374441 : Int) * (205016842849112374441 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (42031905851817639743022495072832990062481 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G009082P07AtanP1 * (q11EdgeS000G009082P07AtanDown ^ 2)) = N3.frac (42031905851817639743022495072832990062481) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (42031905851817639743022495072832990062481 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (42031905851817639743022495072832990062481 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G009082P07AtanP1 * (q11EdgeS000G009082P07AtanDown ^ 2)) = q11EdgeS000G009082P07AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G009082P07AtanDown ^ 2) 1 q11EdgeS000G009082P07AtanP1 q11EdgeS000G009082P07AtanP2 q11EdgeS000G009082P07AtanP1_exact hBridge19
private theorem root158SharedFracBridge_55c2760d9890e3f2 : q11EdgeS000G009082P07AtanP3 = N3.frac (8617248636670783840125602252718939469396680729592998857448121) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G009082P07AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G009082P07AtanP3_exact : (q11EdgeS000G009082P07AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G009082P07AtanP3 := by
  have hBridge1 : q11EdgeS000G009082P07AtanP3 = N3.frac (8617248636670783840125602252718939469396680729592998857448121) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_55c2760d9890e3f2
  have hBridge2 : q11EdgeS000G009082P07AtanP2 = N3.frac (42031905851817639743022495072832990062481) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_fd6f8d139bb18df9
  have hBridge3 : q11EdgeS000G009082P07AtanDown = N3.frac (14318409229) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (14318409229 : Int) * (14318409229 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (205016842849112374441 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G009082P07AtanDown * q11EdgeS000G009082P07AtanDown) = N3.frac (205016842849112374441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G009082P07AtanDown ^ 2) = (q11EdgeS000G009082P07AtanDown * q11EdgeS000G009082P07AtanDown) := pow_two q11EdgeS000G009082P07AtanDown
  have hBridge10 : (q11EdgeS000G009082P07AtanDown ^ 2) = N3.frac (205016842849112374441) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (42031905851817639743022495072832990062481 : Int) * (205016842849112374441 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (8617248636670783840125602252718939469396680729592998857448121 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G009082P07AtanP2 * (q11EdgeS000G009082P07AtanDown ^ 2)) = N3.frac (8617248636670783840125602252718939469396680729592998857448121) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (8617248636670783840125602252718939469396680729592998857448121 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (8617248636670783840125602252718939469396680729592998857448121 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G009082P07AtanP2 * (q11EdgeS000G009082P07AtanDown ^ 2)) = q11EdgeS000G009082P07AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G009082P07AtanDown ^ 2) 2 q11EdgeS000G009082P07AtanP2 q11EdgeS000G009082P07AtanP3 q11EdgeS000G009082P07AtanP2_exact hBridge19
private theorem root158SharedFracBridge_7de69edde95032eb : q11EdgeS000G009082P07AtanP4 = N3.frac (1766681109536061947599183228902225144086180369534180799092321461631456100283875361) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G009082P07AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G009082P07AtanP4_exact : (q11EdgeS000G009082P07AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G009082P07AtanP4 := by
  have hBridge1 : q11EdgeS000G009082P07AtanP4 = N3.frac (1766681109536061947599183228902225144086180369534180799092321461631456100283875361) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_7de69edde95032eb
  have hBridge2 : q11EdgeS000G009082P07AtanP3 = N3.frac (8617248636670783840125602252718939469396680729592998857448121) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_55c2760d9890e3f2
  have hBridge3 : q11EdgeS000G009082P07AtanDown = N3.frac (14318409229) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (14318409229 : Int) * (14318409229 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (205016842849112374441 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G009082P07AtanDown * q11EdgeS000G009082P07AtanDown) = N3.frac (205016842849112374441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G009082P07AtanDown ^ 2) = (q11EdgeS000G009082P07AtanDown * q11EdgeS000G009082P07AtanDown) := pow_two q11EdgeS000G009082P07AtanDown
  have hBridge10 : (q11EdgeS000G009082P07AtanDown ^ 2) = N3.frac (205016842849112374441) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (8617248636670783840125602252718939469396680729592998857448121 : Int) * (205016842849112374441 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (1766681109536061947599183228902225144086180369534180799092321461631456100283875361 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G009082P07AtanP3 * (q11EdgeS000G009082P07AtanDown ^ 2)) = N3.frac (1766681109536061947599183228902225144086180369534180799092321461631456100283875361) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1766681109536061947599183228902225144086180369534180799092321461631456100283875361 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (1766681109536061947599183228902225144086180369534180799092321461631456100283875361 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G009082P07AtanP3 * (q11EdgeS000G009082P07AtanDown ^ 2)) = q11EdgeS000G009082P07AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G009082P07AtanDown ^ 2) 3 q11EdgeS000G009082P07AtanP3 q11EdgeS000G009082P07AtanP4 q11EdgeS000G009082P07AtanP3_exact hBridge19
private theorem root158SharedFracBridge_f8edda726e273a23 : q11EdgeS000G009082P07AtanP5 = N3.frac (362199383398250297411379995611306716658937285127680721196315287939577151398584797002125583924006048201) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G009082P07AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G009082P07AtanP5_exact : (q11EdgeS000G009082P07AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G009082P07AtanP5 := by
  have hBridge1 : q11EdgeS000G009082P07AtanP5 = N3.frac (362199383398250297411379995611306716658937285127680721196315287939577151398584797002125583924006048201) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_f8edda726e273a23
  have hBridge2 : q11EdgeS000G009082P07AtanP4 = N3.frac (1766681109536061947599183228902225144086180369534180799092321461631456100283875361) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_7de69edde95032eb
  have hBridge3 : q11EdgeS000G009082P07AtanDown = N3.frac (14318409229) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (14318409229 : Int) * (14318409229 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (205016842849112374441 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G009082P07AtanDown * q11EdgeS000G009082P07AtanDown) = N3.frac (205016842849112374441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G009082P07AtanDown ^ 2) = (q11EdgeS000G009082P07AtanDown * q11EdgeS000G009082P07AtanDown) := pow_two q11EdgeS000G009082P07AtanDown
  have hBridge10 : (q11EdgeS000G009082P07AtanDown ^ 2) = N3.frac (205016842849112374441) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1766681109536061947599183228902225144086180369534180799092321461631456100283875361 : Int) * (205016842849112374441 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (362199383398250297411379995611306716658937285127680721196315287939577151398584797002125583924006048201 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G009082P07AtanP4 * (q11EdgeS000G009082P07AtanDown ^ 2)) = N3.frac (362199383398250297411379995611306716658937285127680721196315287939577151398584797002125583924006048201) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (362199383398250297411379995611306716658937285127680721196315287939577151398584797002125583924006048201 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (362199383398250297411379995611306716658937285127680721196315287939577151398584797002125583924006048201 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G009082P07AtanP4 * (q11EdgeS000G009082P07AtanDown ^ 2)) = q11EdgeS000G009082P07AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G009082P07AtanDown ^ 2) 4 q11EdgeS000G009082P07AtanP4 q11EdgeS000G009082P07AtanP5 q11EdgeS000G009082P07AtanP4_exact hBridge19
private theorem root158SharedFracBridge_64e3dfbe6ce7ca6f : q11EdgeS000G009082P07AtanP6 = N3.frac (74256974066204482759196327122015266390848918761932516782422235400035386637536703912150135493064521080855194930796206430641) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS000G009082P07AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G009082P07AtanP6_exact : (q11EdgeS000G009082P07AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G009082P07AtanP6 := by
  have hBridge1 : q11EdgeS000G009082P07AtanP6 = N3.frac (74256974066204482759196327122015266390848918761932516782422235400035386637536703912150135493064521080855194930796206430641) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_64e3dfbe6ce7ca6f
  have hBridge2 : q11EdgeS000G009082P07AtanP5 = N3.frac (362199383398250297411379995611306716658937285127680721196315287939577151398584797002125583924006048201) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_f8edda726e273a23
  have hBridge3 : q11EdgeS000G009082P07AtanDown = N3.frac (14318409229) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (14318409229 : Int) * (14318409229 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (205016842849112374441 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G009082P07AtanDown * q11EdgeS000G009082P07AtanDown) = N3.frac (205016842849112374441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G009082P07AtanDown ^ 2) = (q11EdgeS000G009082P07AtanDown * q11EdgeS000G009082P07AtanDown) := pow_two q11EdgeS000G009082P07AtanDown
  have hBridge10 : (q11EdgeS000G009082P07AtanDown ^ 2) = N3.frac (205016842849112374441) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (362199383398250297411379995611306716658937285127680721196315287939577151398584797002125583924006048201 : Int) * (205016842849112374441 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (74256974066204482759196327122015266390848918761932516782422235400035386637536703912150135493064521080855194930796206430641 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G009082P07AtanP5 * (q11EdgeS000G009082P07AtanDown ^ 2)) = N3.frac (74256974066204482759196327122015266390848918761932516782422235400035386637536703912150135493064521080855194930796206430641) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (74256974066204482759196327122015266390848918761932516782422235400035386637536703912150135493064521080855194930796206430641 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (74256974066204482759196327122015266390848918761932516782422235400035386637536703912150135493064521080855194930796206430641 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G009082P07AtanP5 * (q11EdgeS000G009082P07AtanDown ^ 2)) = q11EdgeS000G009082P07AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G009082P07AtanDown ^ 2) 5 q11EdgeS000G009082P07AtanP5 q11EdgeS000G009082P07AtanP6 q11EdgeS000G009082P07AtanP5_exact hBridge19
def q11EdgeS000G009082P07AtanSeries : QI := ⟨((2013328922077482527208327927273031882362760203597265003279128471734832448241184969346644351328579395693232953383211112562513813035989584996839107103217544529051 : Rat) / (45045 * 2 ^ 520)), ((2013328922218101690657319165600893444569339357144869571906619728724312423981318895660988557559804199503244464482479089718721240878117725326792677441991891024741 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS000G009082P07AtanShifted : QI := ⟨((2013328922077482527208327927273031882362760203597265003279128471734832448241184969346644351328579395693232953383211112562513813035989584996839107103217544529051 : Rat) / (45045 * 2 ^ 520)), ((2013328922218101690657319165600893444569339357144869571906619728724312423981318895660988557559804199503244464482479089718721240878117725326792677441991891024741 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS000G009082P07AtanPositive : QI := ⟨((4593873394020153781848450400423526517470608331029319165262809232349516861470841566184925600902438480286058271989684466810689618252199605777915950214776793397469471586810061807 : Rat) / (859165191650390625 * 2 ^ 520)), ((4593873394022835879554712097521864069517097635710794956475029339232124663979301953273927755976969908546473602087517261538560334513275603673264670197160377172933214658574687249 : Rat) / (859165191650390625 * 2 ^ 520))⟩
def q11EdgeS000G009082P07AtanValue : QI := ⟨((856395613133 : Rat) / 549755813888), ((428197806567 : Rat) / 274877906944)⟩
private theorem root158SharedFracBridge_0f5d666bb264c0ca : q11EdgeS000G009082P07AtanSeries.lo = N3.frac (2013328922077482527208327927273031882362760203597265003279128471734832448241184969346644351328579395693232953383211112562513813035989584996839107103217544529051) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G009082P07AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_d113574043e323dc : q11EdgeS000G009082P07AtanSeries.hi = N3.frac (2013328922218101690657319165600893444569339357144869571906619728724312423981318895660988557559804199503244464482479089718721240878117725326792677441991891024741) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G009082P07AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G009082P07AtanSeries_exact : atser q11EdgeS000G009082P07AtanRatio = q11EdgeS000G009082P07AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G009082P07AtanRatio q11EdgeS000G009082P07AtanDown q11EdgeS000G009082P07AtanUp q11EdgeS000G009082P07AtanH0 q11EdgeS000G009082P07AtanP6 q11EdgeS000G009082P07AtanSeries
    q11EdgeS000G009082P07AtanDown_exact q11EdgeS000G009082P07AtanUp_exact q11EdgeS000G009082P07AtanH0_exact q11EdgeS000G009082P07AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G009082P07AtanDown = N3.frac (14318409229) (1099511627776) := rfl
  have hBridge5 : q11EdgeS000G009082P07AtanUp = N3.frac (7159204615) (549755813888) := rfl
  have hBridge6 : q11EdgeS000G009082P07AtanH0 = N3.frac (8946990089146987819949835672399402734104344903234759888921903808528284308277818194050530952444612528599860756017664726949293) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_fa0039548a678847
  have hBridge7 : q11EdgeS000G009082P07AtanP6 = N3.frac (74256974066204482759196327122015266390848918761932516782422235400035386637536703912150135493064521080855194930796206430641) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_64e3dfbe6ce7ca6f
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (14318409229 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 14318409229 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS000G009082P07AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (14318409229 : Int) * (8946990089146987819949835672399402734104344903234759888921903808528284308277818194050530952444612528599860756017664726949293 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (128106665464213763138720317408717028682087485111475697947138402352281634947180993125677235281833100140833272697078247913378521906225097 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G009082P07AtanDown * q11EdgeS000G009082P07AtanH0) = N3.frac (128106665464213763138720317408717028682087485111475697947138402352281634947180993125677235281833100140833272697078247913378521906225097) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (14318409229 : Int) * (74256974066204482759196327122015266390848918761932516782422235400035386637536703912150135493064521080855194930796206430641 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (1063241742787155922940448074886766399369624679545525802172631920326677186957488819121970905277495504136582078309706418474679242785789 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS000G009082P07AtanDown * q11EdgeS000G009082P07AtanP6) = N3.frac (1063241742787155922940448074886766399369624679545525802172631920326677186957488819121970905277495504136582078309706418474679242785789) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1063241742787155922940448074886766399369624679545525802172631920326677186957488819121970905277495504136582078309706418474679242785789 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (1063241742787155922940448074886766399369624679545525802172631920326677186957488819121970905277495504136582078309706418474679242785789 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS000G009082P07AtanDown * q11EdgeS000G009082P07AtanP6) / (13 : Rat)) = N3.frac (1063241742787155922940448074886766399369624679545525802172631920326677186957488819121970905277495504136582078309706418474679242785789) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((128106665464213763138720317408717028682087485111475697947138402352281634947180993125677235281833100140833272697078247913378521906225097 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (1063241742787155922940448074886766399369624679545525802172631920326677186957488819121970905277495504136582078309706418474679242785789 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (2013328922077482527208327927273031882362760203597265003279128471734832448241184969346644351328579395693232953383211112562513813035989584996839107103217544529051 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS000G009082P07AtanDown * q11EdgeS000G009082P07AtanH0) - ((q11EdgeS000G009082P07AtanDown * q11EdgeS000G009082P07AtanP6) / (13 : Rat))) = N3.frac (2013328922077482527208327927273031882362760203597265003279128471734832448241184969346644351328579395693232953383211112562513813035989584996839107103217544529051) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((128106665464213763138720317408717028682087485111475697947138402352281634947180993125677235281833100140833272697078247913378521906225097 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (1063241742787155922940448074886766399369624679545525802172631920326677186957488819121970905277495504136582078309706418474679242785789 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (2013328922077482527208335295538309397353306180902423968570276103233861698734994025685852215201485011090749468641584685606357479549792271262319136630370050046821 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS000G009082P07AtanDown * q11EdgeS000G009082P07AtanH0) + ((q11EdgeS000G009082P07AtanDown * q11EdgeS000G009082P07AtanP6) / (13 : Rat))) = N3.frac (2013328922077482527208335295538309397353306180902423968570276103233861698734994025685852215201485011090749468641584685606357479549792271262319136630370050046821) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((7159204615 : Int) * 1099511627776 - (14318409229 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS000G009082P07AtanUp - q11EdgeS000G009082P07AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((2013328922077482527208335295538309397353306180902423968570276103233861698734994025685852215201485011090749468641584685606357479549792271262319136630370050046821 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (2013328922218101690657319165600893444569339357144869571906619728724312423981318895660988557559804199503244464482479089718721240878117725326792677441991891024741 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS000G009082P07AtanDown * q11EdgeS000G009082P07AtanH0) + ((q11EdgeS000G009082P07AtanDown * q11EdgeS000G009082P07AtanP6) / (13 : Rat))) + (q11EdgeS000G009082P07AtanUp - q11EdgeS000G009082P07AtanDown)) = N3.frac (2013328922218101690657319165600893444569339357144869571906619728724312423981318895660988557559804199503244464482479089718721240878117725326792677441991891024741) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS000G009082P07AtanSeries.lo = N3.frac (2013328922077482527208327927273031882362760203597265003279128471734832448241184969346644351328579395693232953383211112562513813035989584996839107103217544529051) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0f5d666bb264c0ca
  have hBridge52 : q11EdgeS000G009082P07AtanSeries.hi = N3.frac (2013328922218101690657319165600893444569339357144869571906619728724312423981318895660988557559804199503244464482479089718721240878117725326792677441991891024741) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d113574043e323dc
  have hInt53 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (2013328922077482527208327927273031882362760203597265003279128471734832448241184969346644351328579395693232953383211112562513813035989584996839107103217544529051 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (2013328922077482527208327927273031882362760203597265003279128471734832448241184969346644351328579395693232953383211112562513813035989584996839107103217544529051 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS000G009082P07AtanDown * q11EdgeS000G009082P07AtanH0) - ((q11EdgeS000G009082P07AtanDown * q11EdgeS000G009082P07AtanP6) / (13 : Rat))) = q11EdgeS000G009082P07AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (2013328922218101690657319165600893444569339357144869571906619728724312423981318895660988557559804199503244464482479089718721240878117725326792677441991891024741 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (2013328922218101690657319165600893444569339357144869571906619728724312423981318895660988557559804199503244464482479089718721240878117725326792677441991891024741 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS000G009082P07AtanDown * q11EdgeS000G009082P07AtanH0) + ((q11EdgeS000G009082P07AtanDown * q11EdgeS000G009082P07AtanP6) / (13 : Rat))) + (q11EdgeS000G009082P07AtanUp - q11EdgeS000G009082P07AtanDown)) = q11EdgeS000G009082P07AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_5acca3d5ee7c8e7d : q11EdgeS000G009082P07AtanShifted.lo = N3.frac (2013328922077482527208327927273031882362760203597265003279128471734832448241184969346644351328579395693232953383211112562513813035989584996839107103217544529051) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G009082P07AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_694f1b58760d7b22 : q11EdgeS000G009082P07AtanShifted.hi = N3.frac (2013328922218101690657319165600893444569339357144869571906619728724312423981318895660988557559804199503244464482479089718721240878117725326792677441991891024741) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G009082P07AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G009082P07AtanShifted_exact : atanS q11EdgeS000G009082P07AtanReduced = q11EdgeS000G009082P07AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G009082P07AtanReduced q11EdgeS000G009082P07AtanRatio q11EdgeS000G009082P07AtanIndex q11EdgeS000G009082P07AtanSeries q11EdgeS000G009082P07AtanShifted
    q11EdgeS000G009082P07AtanIndex_exact q11EdgeS000G009082P07AtanRatio_exact q11EdgeS000G009082P07AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G009082P07AtanSeries.lo = N3.frac (2013328922077482527208327927273031882362760203597265003279128471734832448241184969346644351328579395693232953383211112562513813035989584996839107103217544529051) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0f5d666bb264c0ca
  have hBridge5 : q11EdgeS000G009082P07AtanSeries.hi = N3.frac (2013328922218101690657319165600893444569339357144869571906619728724312423981318895660988557559804199503244464482479089718721240878117725326792677441991891024741) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d113574043e323dc
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (2013328922077482527208327927273031882362760203597265003279128471734832448241184969346644351328579395693232953383211112562513813035989584996839107103217544529051 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (2013328922077482527208327927273031882362760203597265003279128471734832448241184969346644351328579395693232953383211112562513813035989584996839107103217544529051 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS000G009082P07AtanSeries.lo) = N3.frac (2013328922077482527208327927273031882362760203597265003279128471734832448241184969346644351328579395693232953383211112562513813035989584996839107103217544529051) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (2013328922218101690657319165600893444569339357144869571906619728724312423981318895660988557559804199503244464482479089718721240878117725326792677441991891024741 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (2013328922218101690657319165600893444569339357144869571906619728724312423981318895660988557559804199503244464482479089718721240878117725326792677441991891024741 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS000G009082P07AtanSeries.hi) = N3.frac (2013328922218101690657319165600893444569339357144869571906619728724312423981318895660988557559804199503244464482479089718721240878117725326792677441991891024741) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS000G009082P07AtanShifted.lo = N3.frac (2013328922077482527208327927273031882362760203597265003279128471734832448241184969346644351328579395693232953383211112562513813035989584996839107103217544529051) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5acca3d5ee7c8e7d
  have hBridge17 : q11EdgeS000G009082P07AtanShifted.hi = N3.frac (2013328922218101690657319165600893444569339357144869571906619728724312423981318895660988557559804199503244464482479089718721240878117725326792677441991891024741) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_694f1b58760d7b22
  have hInt18 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (2013328922077482527208327927273031882362760203597265003279128471734832448241184969346644351328579395693232953383211112562513813035989584996839107103217544529051 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (2013328922077482527208327927273031882362760203597265003279128471734832448241184969346644351328579395693232953383211112562513813035989584996839107103217544529051 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS000G009082P07AtanSeries.lo) = q11EdgeS000G009082P07AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (2013328922218101690657319165600893444569339357144869571906619728724312423981318895660988557559804199503244464482479089718721240878117725326792677441991891024741 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (2013328922218101690657319165600893444569339357144869571906619728724312423981318895660988557559804199503244464482479089718721240878117725326792677441991891024741 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS000G009082P07AtanSeries.hi) = q11EdgeS000G009082P07AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS000G009082P07AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_0cc444213a073b87 : q11EdgeS000G009082P07AtanPositive.lo = N3.frac (4593873394020153781848450400423526517470608331029319165262809232349516861470841566184925600902438480286058271989684466810689618252199605777915950214776793397469471586810061807) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G009082P07AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_14da0723b12015af : q11EdgeS000G009082P07AtanPositive.hi = N3.frac (4593873394022835879554712097521864069517097635710794956475029339232124663979301953273927755976969908546473602087517261538560334513275603673264670197160377172933214658574687249) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G009082P07AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G009082P07AtanPositive_exact : atanP q11EdgeS000G009082P07AtanMagnitude = q11EdgeS000G009082P07AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G009082P07AtanMagnitude q11EdgeS000G009082P07AtanReduced q11EdgeS000G009082P07AtanShifted q11EdgeS000G009082P07AtanPositive
    q11EdgeS000G009082P07AtanReduced_exact q11EdgeS000G009082P07AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G009082P07AtanMagnitude = N3.frac (200208171093021930283) (2607214378125000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (2607214378125000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2607214378124999999 rfl
  have hInt7 : (1 : Int) * 2607214378125000000 < (200208171093021930283 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 197600956714896930282 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G009082P07AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G009082P07AtanShifted.lo = N3.frac (2013328922077482527208327927273031882362760203597265003279128471734832448241184969346644351328579395693232953383211112562513813035989584996839107103217544529051) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5acca3d5ee7c8e7d
  have hBridge24 : q11EdgeS000G009082P07AtanShifted.hi = N3.frac (2013328922218101690657319165600893444569339357144869571906619728724312423981318895660988557559804199503244464482479089718721240878117725326792677441991891024741) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_694f1b58760d7b22
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (2013328922218101690657319165600893444569339357144869571906619728724312423981318895660988557559804199503244464482479089718721240878117725326792677441991891024741 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4593873394020153781848450400423526517470608331029319165262809232349516861470841566184925600902438480286058271989684466810689618252199605777915950214776793397469471586810061807 : Int) * 100000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G009082P07AtanShifted.hi) = N3.frac (4593873394020153781848450400423526517470608331029319165262809232349516861470841566184925600902438480286058271989684466810689618252199605777915950214776793397469471586810061807) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (2013328922077482527208327927273031882362760203597265003279128471734832448241184969346644351328579395693232953383211112562513813035989584996839107103217544529051 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4593873394022835879554712097521864069517097635710794956475029339232124663979301953273927755976969908546473602087517261538560334513275603673264670197160377172933214658574687249 : Int) * 200000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G009082P07AtanShifted.lo) = N3.frac (4593873394022835879554712097521864069517097635710794956475029339232124663979301953273927755976969908546473602087517261538560334513275603673264670197160377172933214658574687249) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G009082P07AtanPositive.lo = N3.frac (4593873394020153781848450400423526517470608331029319165262809232349516861470841566184925600902438480286058271989684466810689618252199605777915950214776793397469471586810061807) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0cc444213a073b87
  have hBridge46 : q11EdgeS000G009082P07AtanPositive.hi = N3.frac (4593873394022835879554712097521864069517097635710794956475029339232124663979301953273927755976969908546473602087517261538560334513275603673264670197160377172933214658574687249) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_14da0723b12015af
  have hInt47 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (4593873394020153781848450400423526517470608331029319165262809232349516861470841566184925600902438480286058271989684466810689618252199605777915950214776793397469471586810061807 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4593873394020153781848450400423526517470608331029319165262809232349516861470841566184925600902438480286058271989684466810689618252199605777915950214776793397469471586810061807 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G009082P07AtanShifted.hi) = q11EdgeS000G009082P07AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (4593873394022835879554712097521864069517097635710794956475029339232124663979301953273927755976969908546473602087517261538560334513275603673264670197160377172933214658574687249 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4593873394022835879554712097521864069517097635710794956475029339232124663979301953273927755976969908546473602087517261538560334513275603673264670197160377172933214658574687249 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G009082P07AtanShifted.lo) = q11EdgeS000G009082P07AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G009082P07AtanValue_exact : atanI q11EdgeS000G009082P07AtanArgument = q11EdgeS000G009082P07AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G009082P07AtanArgument q11EdgeS000G009082P07AtanMagnitude q11EdgeS000G009082P07AtanPositive q11EdgeS000G009082P07AtanValue
    q11EdgeS000G009082P07AtanMagnitude_exact q11EdgeS000G009082P07AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G009082P07AtanArgument = N3.frac (200208171093021930283) (2607214378125000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (2607214378125000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2607214378124999999 rfl
  have hInt7 : (0 : Int) * 2607214378125000000 ≤ (200208171093021930283 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 200208171093021930283 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G009082P07AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G009082P07AtanPositive.lo = N3.frac (4593873394020153781848450400423526517470608331029319165262809232349516861470841566184925600902438480286058271989684466810689618252199605777915950214776793397469471586810061807) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0cc444213a073b87
  have hBridge10 : q11EdgeS000G009082P07AtanPositive.hi = N3.frac (4593873394022835879554712097521864069517097635710794956475029339232124663979301953273927755976969908546473602087517261538560334513275603673264670197160377172933214658574687249) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_14da0723b12015af
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1712791226266 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) ≤ (4593873394020153781848450400423526517470608331029319165262809232349516861470841566184925600902438480286058271989684466810689618252199605777915950214776793397469471586810061807 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 2509658896535125132811273014623118475683419981126970917352231081726234785191428241092820752035388968872474441082844741422974741206633971039739379827918649280112748749737951232 rfl
  have hInt13 : (4593873394020153781848450400423526517470608331029319165262809232349516861470841566184925600902438480286058271989684466810689618252199605777915950214776793397469471586810061807 : Int) * 1099511627776 < ((1712791226266 : Int)+1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 439338702118509077883609583248865600548552838153226151493266111791572151989543065401517274141018086304759372647674126549229085215554179562004290677350189119887251250262048767 rfl
  have hBridge14 : (rdn q11EdgeS000G009082P07AtanPositive.lo) = N3.frac (1712791226266) 1099511627776 := root129_rdn_cert (1712791226266 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1712791226268 : Int)-1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) < (4593873394022835879554712097521864069517097635710794956475029339232124663979301953273927755976969908546473602087517261538560334513275603673264670197160377172933214658574687249 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 2509658912747565406549768210893709815955311551532419829799539768084044067854270648168512012938409535387742088468728064149473949942867027426587950703253644985878453218101428223 rfl
  have hInt17 : (4593873394022835879554712097521864069517097635710794956475029339232124663979301953273927755976969908546473602087517261538560334513275603673264670197160377172933214658574687249 : Int) * 1099511627776 ≤ (1712791226268 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 439338685906068804145114386978274260276661267747777239045957425433762869326700658325826013237997519789491725261790803822729876479321123175155719802015193414121546781898571776 rfl
  have hBridge18 : (rup q11EdgeS000G009082P07AtanPositive.hi) = N3.frac (1712791226268) 1099511627776 := root129_rup_cert (1712791226268 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G009082P07AtanValue.lo = N3.frac (856395613133) (549755813888) := rfl
  have hBridge20 : q11EdgeS000G009082P07AtanValue.hi = N3.frac (428197806567) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1712791226266 : Int) * 549755813888 = (856395613133 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G009082P07AtanPositive.lo) = q11EdgeS000G009082P07AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1712791226268 : Int) * 274877906944 = (428197806567 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G009082P07AtanPositive.hi) = q11EdgeS000G009082P07AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G009082P07 : EV := ⟨⟨((-515454257143 : Rat) / 549755813888), ((-1030908514283 : Rat) / 1099511627776)⟩, ⟨((545208422131 : Rat) / 2199023255552), ((545208422133 : Rat) / 2199023255552)⟩, ⟨((856395613133 : Rat) / 549755813888), ((428197806567 : Rat) / 274877906944)⟩⟩
theorem q11EdgeS000G009082P07AtU_exact : edge q11EdgeS000G009082P07U q11EdgeS000G009082Y = q11EdgeS000G009082P07 := by
  refine q11Edge082_exact q11EdgeS000G009082P07U q11EdgeS000G009082Y q11EdgeS000G009082P07LogArgument q11EdgeS000G009082P07AtanArgument q11EdgeS000G009082P07LogValue q11EdgeS000G009082P07AtanValue q11EdgeS000G009082P07
    q11EdgeS000G009082P07LogArgument_exact q11EdgeS000G009082P07AtanArgument_exact q11EdgeS000G009082P07LogValue_exact q11EdgeS000G009082P07AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G009082P07U = N3.frac (200208171093021930283) (156258295880628975625) := rfl
  have hBridge5 : q11EdgeS000G009082Y = N3.frac (4171543005000000) (250013273409006361) := rfl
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
  have hInt17 : 0 < (156258295880628975625 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 156258295880628975624 rfl
  have hInt18 : (0 : Int) * 156258295880628975625 ≤ (200208171093021930283 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 200208171093021930283 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G009082P07U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (250013273409006361 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 250013273409006360 rfl
  have hInt22 : (0 : Int) * 250013273409006361 ≤ (4171543005000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4171543005000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G009082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G009082P07LogValue.lo = N3.frac (545208422131) (1099511627776) := rfl
  have hBridge25 : q11EdgeS000G009082P07LogValue.hi = N3.frac (545208422133) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (545208422131 : Int) * (2199023255552 : Int) = (545208422131 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G009082P07LogValue.lo) = N3.frac (545208422131) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (545208422133 : Int) * (2199023255552 : Int) = (545208422133 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G009082P07LogValue.hi) = N3.frac (545208422133) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G009082P07AtanValue.lo = N3.frac (856395613133) (549755813888) := rfl
  have hBridge37 : q11EdgeS000G009082P07AtanValue.hi = N3.frac (428197806567) (274877906944) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((545208422131 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1653814833421 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G009082P07LogValue.lo) - (1 : Rat)) = N3.frac (-1653814833421) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (156258295880628975625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (343615626514428400752310353920000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (200208171093021930283 : Int) * (-1653814833421 : Int) * (343615626514428400752310353920000 : Int) = (-331107243125729131126479520388143 : Int) * 156258295880628975625 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS000G009082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G009082P07LogValue.lo) - (1 : Rat))) = N3.frac (-331107243125729131126479520388143) (343615626514428400752310353920000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (250013273409006361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (2147597665715177504701939712 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (4171543005000000 : Int) * (856395613133 : Int) * (2147597665715177504701939712 : Int) = (55820173898088316947890625 : Int) * 250013273409006361 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS000G009082Y * q11EdgeS000G009082P07AtanValue.lo) = N3.frac (55820173898088316947890625) (2147597665715177504701939712) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (343615626514428400752310353920000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2147597665715177504701939712 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (343615626514428400752310353920000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-331107243125729131126479520388143 : Int) * 2147597665715177504701939712 + (55820173898088316947890625 : Int) * 343615626514428400752310353920000) * (343615626514428400752310353920000 : Int) = (-322176015302035000414817020388143 : Int) * 343615626514428400752310353920000 * 2147597665715177504701939712 := rfl
  have hBridge57 : ((q11EdgeS000G009082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G009082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS000G009082Y * q11EdgeS000G009082P07AtanValue.lo)) = N3.frac (-322176015302035000414817020388143) (343615626514428400752310353920000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((545208422133 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1653814833419 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G009082P07LogValue.hi) - (1 : Rat)) = N3.frac (-1653814833419) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (156258295880628975625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (343615626514428400752310353920000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (200208171093021930283 : Int) * (-1653814833419 : Int) * (343615626514428400752310353920000 : Int) = (-331107243125328714784293476527577 : Int) * 156258295880628975625 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS000G009082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G009082P07LogValue.hi) - (1 : Rat))) = N3.frac (-331107243125328714784293476527577) (343615626514428400752310353920000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (250013273409006361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (1073798832857588752350969856 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (4171543005000000 : Int) * (428197806567 : Int) * (1073798832857588752350969856 : Int) = (27910086949076748653671875 : Int) * 250013273409006361 * 274877906944 := rfl
  have hBridge72 : (q11EdgeS000G009082Y * q11EdgeS000G009082P07AtanValue.hi) = N3.frac (27910086949076748653671875) (1073798832857588752350969856) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (343615626514428400752310353920000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1073798832857588752350969856 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (343615626514428400752310353920000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-331107243125328714784293476527577 : Int) * 1073798832857588752350969856 + (27910086949076748653671875 : Int) * 343615626514428400752310353920000) * (343615626514428400752310353920000 : Int) = (-322176015301624155215118476527577 : Int) * 343615626514428400752310353920000 * 1073798832857588752350969856 := rfl
  have hBridge77 : ((q11EdgeS000G009082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G009082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS000G009082Y * q11EdgeS000G009082P07AtanValue.hi)) = N3.frac (-322176015301624155215118476527577) (343615626514428400752310353920000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (343615626514428400752310353920000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-1030908514286 : Int) * 343615626514428400752310353920000 ≤ (-322176015302035000414817020388143 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 316463770666974325484746841260032 rfl
  have hInt80 : (-322176015302035000414817020388143 : Int) * 1099511627776 < ((-1030908514286 : Int)+1) * 343615626514428400752310353920000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 27151855847454075267563512659967 rfl
  have hBridge81 : (rdn ((q11EdgeS000G009082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G009082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS000G009082Y * q11EdgeS000G009082P07AtanValue.lo))) = N3.frac (-1030908514286) 1099511627776 := root129_rdn_cert (-1030908514286 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (343615626514428400752310353920000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-1030908514283 : Int)-1) * 343615626514428400752310353920000 < (-322176015301624155215118476527577 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 80961591922619268607979970101247 rfl
  have hInt84 : (-322176015301624155215118476527577 : Int) * 1099511627776 ≤ (-1030908514283 : Int) * 343615626514428400752310353920000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 262654034591809132144330383818752 rfl
  have hBridge85 : (rup ((q11EdgeS000G009082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G009082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS000G009082Y * q11EdgeS000G009082P07AtanValue.hi))) = N3.frac (-1030908514283) 1099511627776 := root129_rup_cert (-1030908514283 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G009082P07.g.lo = N3.frac (-515454257143) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-1030908514286 : Int) * 549755813888 = (-515454257143 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G009082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G009082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS000G009082Y * q11EdgeS000G009082P07AtanValue.lo))) = q11EdgeS000G009082P07.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G009082P07.g.hi = N3.frac (-1030908514283) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-1030908514283 : Int) * 1099511627776 = (-1030908514283 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G009082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G009082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS000G009082Y * q11EdgeS000G009082P07AtanValue.hi))) = q11EdgeS000G009082P07.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G009082P07.l.lo = N3.frac (545208422131) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (545208422131 : Int) * 2199023255552 = (545208422131 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G009082P07LogValue.lo) = q11EdgeS000G009082P07.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G009082P07.l.hi = N3.frac (545208422133) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (545208422133 : Int) * 2199023255552 = (545208422133 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G009082P07LogValue.hi) = q11EdgeS000G009082P07.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G009082P07.a.lo = N3.frac (856395613133) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (856395613133 : Int) * 549755813888 = (856395613133 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS000G009082P07AtanValue.lo = q11EdgeS000G009082P07.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G009082P07.a.hi = N3.frac (428197806567) (274877906944) := rfl
  have hInt112 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (428197806567 : Int) * 274877906944 = (428197806567 : Int) * 274877906944 := rfl
  have hBridge115 : q11EdgeS000G009082P07AtanValue.hi = q11EdgeS000G009082P07.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G009082P07_exact : edge (q11EdgeS000G009082X - pinnedEdge 7) q11EdgeS000G009082Y = q11EdgeS000G009082P07 := by
  rw [q11EdgeS000G009082P07U_exact]
  exact q11EdgeS000G009082P07AtU_exact

end Li2Lean.P0.Q11Data
end
