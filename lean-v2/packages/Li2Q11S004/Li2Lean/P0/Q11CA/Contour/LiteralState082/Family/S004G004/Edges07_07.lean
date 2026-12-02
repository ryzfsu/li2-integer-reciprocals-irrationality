/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S004G004.Coordinates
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
def q11EdgeS004G004082P07U : Rat := ((46148187811299551203 : Rat) / 42125940784740000625)
def q11EdgeS004G004082P07LogArgument : Rat := ((2757193903081626355725984860439218747209 : Rat) / 1774594886999420979674293580925000390625)
def q11EdgeS004G004082P07AtanArgument : Rat := ((1073213670030222121 : Rat) / 582574926562500000)
theorem q11EdgeS004G004082P07U_exact : q11EdgeS004G004082X - pinnedEdge 7 = q11EdgeS004G004082P07U := by
  have hBridge1 : q11EdgeS004G004082X = N3.frac (748318969553056415249) (337007526277920005000) := rfl
  have hBridge2 : pinnedEdge 7 = N3.frac (36) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (337007526277920005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (42125940784740000625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((748318969553056415249 : Int) * 32 - (36 : Int) * 337007526277920005000) * (42125940784740000625 : Int) = (46148187811299551203 : Int) * 337007526277920005000 * 32 := rfl
  have hBridge7 : (q11EdgeS004G004082X - pinnedEdge 7) = N3.frac (46148187811299551203) (42125940784740000625) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS004G004082P07U = N3.frac (46148187811299551203) (42125940784740000625) := rfl
  have hInt9 : (42125940784740000625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (42125940784740000625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (46148187811299551203 : Int) * 42125940784740000625 = (46148187811299551203 : Int) * 42125940784740000625 := rfl
  have hBridge12 : (q11EdgeS004G004082X - pinnedEdge 7) = q11EdgeS004G004082P07U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS004G004082P07LogArgument_exact : q11EdgeS004G004082P07U ^ 2 + q11EdgeS004G004082Y ^ 2 = q11EdgeS004G004082P07LogArgument := by
  have hBridge1 : q11EdgeS004G004082P07U = N3.frac (46148187811299551203) (42125940784740000625) := rfl
  have hInt2 : (42125940784740000625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (42125940784740000625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1774594886999420979674293580925000390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (46148187811299551203 : Int) * (46148187811299551203 : Int) * (1774594886999420979674293580925000390625 : Int) = (2129655238266976462071199704189218747209 : Int) * 42125940784740000625 * 42125940784740000625 := rfl
  have hBridge6 : (q11EdgeS004G004082P07U * q11EdgeS004G004082P07U) = N3.frac (2129655238266976462071199704189218747209) (1774594886999420979674293580925000390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G004082P07U ^ 2) = (q11EdgeS004G004082P07U * q11EdgeS004G004082P07U) := pow_two q11EdgeS004G004082P07U
  have hBridge8 : (q11EdgeS004G004082P07U ^ 2) = N3.frac (2129655238266976462071199704189218747209) (1774594886999420979674293580925000390625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G004082Y = N3.frac (40081154947500000) (67401505255584001) := rfl
  have hInt10 : (67401505255584001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (67401505255584001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4542962910718517707966191567168001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (40081154947500000 : Int) * (40081154947500000 : Int) * (4542962910718517707966191567168001 : Int) = (1606498981925503727756250000000000 : Int) * 67401505255584001 * 67401505255584001 := rfl
  have hBridge14 : (q11EdgeS004G004082Y * q11EdgeS004G004082Y) = N3.frac (1606498981925503727756250000000000) (4542962910718517707966191567168001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS004G004082Y ^ 2) = (q11EdgeS004G004082Y * q11EdgeS004G004082Y) := pow_two q11EdgeS004G004082Y
  have hBridge16 : (q11EdgeS004G004082Y ^ 2) = N3.frac (1606498981925503727756250000000000) (4542962910718517707966191567168001) := hBridge15.trans hBridge14
  have hInt17 : (1774594886999420979674293580925000390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (4542962910718517707966191567168001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1774594886999420979674293580925000390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((2129655238266976462071199704189218747209 : Int) * 4542962910718517707966191567168001 + (1606498981925503727756250000000000 : Int) * 1774594886999420979674293580925000390625) * (1774594886999420979674293580925000390625 : Int) = (2757193903081626355725984860439218747209 : Int) * 1774594886999420979674293580925000390625 * 4542962910718517707966191567168001 := rfl
  have hBridge21 : ((q11EdgeS004G004082P07U ^ 2) + (q11EdgeS004G004082Y ^ 2)) = N3.frac (2757193903081626355725984860439218747209) (1774594886999420979674293580925000390625) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G004082P07LogArgument = N3.frac (2757193903081626355725984860439218747209) (1774594886999420979674293580925000390625) := rfl
  have hInt23 : (1774594886999420979674293580925000390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1774594886999420979674293580925000390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2757193903081626355725984860439218747209 : Int) * 1774594886999420979674293580925000390625 = (2757193903081626355725984860439218747209 : Int) * 1774594886999420979674293580925000390625 := rfl
  have hBridge26 : ((q11EdgeS004G004082P07U ^ 2) + (q11EdgeS004G004082Y ^ 2)) = q11EdgeS004G004082P07LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G004082P07AtanArgument_exact : q11EdgeS004G004082P07U / q11EdgeS004G004082Y = q11EdgeS004G004082P07AtanArgument := by
  have hBridge1 : q11EdgeS004G004082P07U = N3.frac (46148187811299551203) (42125940784740000625) := rfl
  have hBridge2 : q11EdgeS004G004082Y = N3.frac (40081154947500000) (67401505255584001) := rfl
  have hInt3 : (42125940784740000625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (67401505255584001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (582574926562500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (40081154947500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (46148187811299551203 : Int) * 67401505255584001 * (582574926562500000 : Int) = (1073213670030222121 : Int) * 42125940784740000625 * (40081154947500000 : Int) := rfl
  have hBridge8 : (q11EdgeS004G004082P07U / q11EdgeS004G004082Y) = N3.frac (1073213670030222121) (582574926562500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G004082P07AtanArgument = N3.frac (1073213670030222121) (582574926562500000) := rfl
  have hInt10 : (582574926562500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (582574926562500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1073213670030222121 : Int) * 582574926562500000 = (1073213670030222121 : Int) * 582574926562500000 := rfl
  have hBridge13 : (q11EdgeS004G004082P07U / q11EdgeS004G004082Y) = q11EdgeS004G004082P07AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G004082P07LogK : Int := 1
def q11EdgeS004G004082P07LogDown : Rat := ((213539353311 : Rat) / 274877906944)
def q11EdgeS004G004082P07LogUp : Rat := ((854157413245 : Rat) / 1099511627776)
def q11EdgeS004G004082P07LogY : Rat := ((-61338553633 : Rat) / 488417260255)
theorem q11EdgeS004G004082P07LogK_exact : logRed q11EdgeS004G004082P07LogArgument = q11EdgeS004G004082P07LogK := by
  have hBridge1 : q11EdgeS004G004082P07LogArgument = N3.frac (2757193903081626355725984860439218747209) (1774594886999420979674293580925000390625) := rfl
  have hInt2 : (1774594886999420979674293580925000390625 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (871292713016208620830972055375205947689 : Int) * 2757193903081626355725984860439218747209 + (-1353730349234643904309325859619995464112 : Int) * 1774594886999420979674293580925000390625 = 1 := rfl
  have hBridge4 : q11EdgeS004G004082P07LogArgument.num = (2757193903081626355725984860439218747209 : Int) ∧ q11EdgeS004G004082P07LogArgument.den = (1774594886999420979674293580925000390625 : Nat) := N3.canonical hInt2 (871292713016208620830972055375205947689) (-1353730349234643904309325859619995464112) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 131 ≤ 2757193903081626355725984860439218747209 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (2757193903081626355725984860439218747209 : Nat) < 2 ^ (131 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 2757193903081626355725984860439218747209 = 131 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 130 ≤ 1774594886999420979674293580925000390625 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (1774594886999420979674293580925000390625 : Nat) < 2 ^ (130 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 1774594886999420979674293580925000390625 = 130 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (1774594886999420979674293580925000390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (3549189773998841959348587161850000781250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2757193903081626355725984860439218747209 : Int) * 1 * (3549189773998841959348587161850000781250 : Int) = (2757193903081626355725984860439218747209 : Int) * 1774594886999420979674293580925000390625 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS004G004082P07LogArgument / pow2z (1 : Int)) = N3.frac (2757193903081626355725984860439218747209) (3549189773998841959348587161850000781250) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (3549189773998841959348587161850000781250 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3549189773998841959348587161850000781249 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (2757193903081626355725984860439218747209 : Int) * 3 ≤ (4 : Int) * 3549189773998841959348587161850000781250 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5925177386750488770216394066082346883373 rfl
  have hBridge42 : (q11EdgeS004G004082P07LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (3549189773998841959348587161850000781250 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3549189773998841959348587161850000781249 rfl
  have hInt45 : (2 : Int) * 3549189773998841959348587161850000781250 ≤ (2757193903081626355725984860439218747209 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1173202161247195148480780257617654679127 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS004G004082P07LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (131 : Int) - 130 = 1 := rfl
  have he : (Nat.log2 q11EdgeS004G004082P07LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G004082P07LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 2757193903081626355725984860439218747209 : Int) - (Nat.log2 1774594886999420979674293580925000390625 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS004G004082P07LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS004G004082P07LogDown_exact : rdn (q11EdgeS004G004082P07LogArgument / pow2z q11EdgeS004G004082P07LogK) = q11EdgeS004G004082P07LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G004082P07LogK = pow2z (1 : Int) := by simp only [q11EdgeS004G004082P07LogK]
  have hBridge8 : pow2z q11EdgeS004G004082P07LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G004082P07LogArgument = N3.frac (2757193903081626355725984860439218747209) (1774594886999420979674293580925000390625) := rfl
  have hInt10 : (1774594886999420979674293580925000390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3549189773998841959348587161850000781250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2757193903081626355725984860439218747209 : Int) * 1 * (3549189773998841959348587161850000781250 : Int) = (2757193903081626355725984860439218747209 : Int) * 1774594886999420979674293580925000390625 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS004G004082P07LogArgument / pow2z q11EdgeS004G004082P07LogK) = N3.frac (2757193903081626355725984860439218747209) (3549189773998841959348587161850000781250) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (3549189773998841959348587161850000781250 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (854157413244 : Int) * 3549189773998841959348587161850000781250 ≤ (2757193903081626355725984860439218747209 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 433959132942618670393362201623950002184 rfl
  have hInt18 : (2757193903081626355725984860439218747209 : Int) * 1099511627776 < ((854157413244 : Int)+1) * 3549189773998841959348587161850000781250 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3115230641056223288955224960226050779065 rfl
  have hBridge19 : (rdn (q11EdgeS004G004082P07LogArgument / pow2z q11EdgeS004G004082P07LogK)) = N3.frac (854157413244) 1099511627776 := root129_rdn_cert (854157413244 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G004082P07LogDown = N3.frac (213539353311) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (854157413244 : Int) * 274877906944 = (213539353311 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS004G004082P07LogArgument / pow2z q11EdgeS004G004082P07LogK)) = q11EdgeS004G004082P07LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G004082P07LogUp_exact : rup (q11EdgeS004G004082P07LogArgument / pow2z q11EdgeS004G004082P07LogK) = q11EdgeS004G004082P07LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G004082P07LogK = pow2z (1 : Int) := by simp only [q11EdgeS004G004082P07LogK]
  have hBridge8 : pow2z q11EdgeS004G004082P07LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G004082P07LogArgument = N3.frac (2757193903081626355725984860439218747209) (1774594886999420979674293580925000390625) := rfl
  have hInt10 : (1774594886999420979674293580925000390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3549189773998841959348587161850000781250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2757193903081626355725984860439218747209 : Int) * 1 * (3549189773998841959348587161850000781250 : Int) = (2757193903081626355725984860439218747209 : Int) * 1774594886999420979674293580925000390625 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS004G004082P07LogArgument / pow2z q11EdgeS004G004082P07LogK) = N3.frac (2757193903081626355725984860439218747209) (3549189773998841959348587161850000781250) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (3549189773998841959348587161850000781250 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((854157413245 : Int)-1) * 3549189773998841959348587161850000781250 < (2757193903081626355725984860439218747209 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 433959132942618670393362201623950002183 rfl
  have hInt18 : (2757193903081626355725984860439218747209 : Int) * 1099511627776 ≤ (854157413245 : Int) * 3549189773998841959348587161850000781250 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3115230641056223288955224960226050779066 rfl
  have hBridge19 : (rup (q11EdgeS004G004082P07LogArgument / pow2z q11EdgeS004G004082P07LogK)) = N3.frac (854157413245) 1099511627776 := root129_rup_cert (854157413245 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G004082P07LogUp = N3.frac (854157413245) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (854157413245 : Int) * 1099511627776 = (854157413245 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS004G004082P07LogArgument / pow2z q11EdgeS004G004082P07LogK)) = q11EdgeS004G004082P07LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G004082P07LogY_exact : logCoordinate q11EdgeS004G004082P07LogDown = q11EdgeS004G004082P07LogY := by
  have hBridge1 : q11EdgeS004G004082P07LogDown = N3.frac (213539353311) (274877906944) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((213539353311 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-61338553633 : Int) * 274877906944 * 1 := rfl
  have hBridge7 : (q11EdgeS004G004082P07LogDown - (1 : Rat)) = N3.frac (-61338553633) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((213539353311 : Int) * 1 + (1 : Int) * 274877906944) * (274877906944 : Int) = (488417260255 : Int) * 274877906944 * 1 := rfl
  have hBridge13 : (q11EdgeS004G004082P07LogDown + (1 : Rat)) = N3.frac (488417260255) (274877906944) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (488417260255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (488417260255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-61338553633 : Int) * 274877906944 * (488417260255 : Int) = (-61338553633 : Int) * 274877906944 * (488417260255 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G004082P07LogDown - (1 : Rat)) / (q11EdgeS004G004082P07LogDown + (1 : Rat))) = N3.frac (-61338553633) (488417260255) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G004082P07LogDown = ((q11EdgeS004G004082P07LogDown - (1 : Rat)) / (q11EdgeS004G004082P07LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G004082P07LogDown = N3.frac (-61338553633) (488417260255) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G004082P07LogY = N3.frac (-61338553633) (488417260255) := rfl
  have hInt23 : (488417260255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (488417260255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-61338553633 : Int) * 488417260255 = (-61338553633 : Int) * 488417260255 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G004082P07LogDown = q11EdgeS004G004082P07LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G004082P07LogH0 : Rat := ((76885457893078357150738826214003754584678488172925726270996314810189486962376513377100717723638469240700462585581553316 : Rat) / 76479532765808337620656802009847556240670802113483341532768323857534547907674352177298718692682506896083370772451171875)
def q11EdgeS004G004082P07LogH1 : Rat := ((107889423720267232809982560476351118922639507725810948490463868405188923179028662316915676527169 : Rat) / 320599779824992170855509240466880856333111759752190122227783810264931720480152871855020976171875)
def q11EdgeS004G004082P07LogH2 : Rat := ((271854536440907757776692158385162819651081606794033573941339301892241696 : Rat) / 1343944126052312139664472460268932784403000676099596009625316640317171875)
def q11EdgeS004G004082P07LogH3 : Rat := ((5703772863704384657920977660546082845473781312623 : Rat) / 39436398566946209177015497527393697161794267683125)
def q11EdgeS004G004082P07LogH4 : Rat := ((2657927384721100186803476 : Rat) / 23616590591385039863837475)
def q11EdgeS004G004082P07LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G004082P07LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G004082P07LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G004082P07LogP1 : Rat := ((3762418161788417498689 : Rat) / 238551420115000402665025)
def q11EdgeS004G004082P07LogP2 : Rat := ((14155790424155334552656976734097019316718721 : Rat) / 56906780038883418725852088784117889122358250625)
def q11EdgeS004G004082P07LogP3 : Rat := ((53260002986312596684125667301322881768911967047829970889799256769 : Rat) / 13575193192447597370348206669383159438414148243430262723488046871890625)
def q11EdgeS004G004082P07LogP4 : Rat := ((200386402532607866522060038841891903738862173335995890896770950586290995496146231875841 : Rat) / 3238381614393860311671810509766473296294058179315051739674583942070017378587402746010312890625)
def q11EdgeS004G004082P07LogP5 : Rat := ((753937440264128377950108386154506863889165441529594976675869831810709137053670153044336652222924161628272449 : Rat) / 772520532987963006269260626362096527683543455691750924573417412702369170784589415932310289825075827233165361337890625)
def q11EdgeS004G004082P07LogP6 : Rat := ((2836627918102026716855991195222324851744129969456309355158127619354676160238921037076833967731942608098753552309851206664792319361 : Rat) / 184285870212275590413616499101181151374606548279839134855070649084097542643895595162650739556565854643151148345184524690505974130761962890625)
theorem q11EdgeS004G004082P07LogH6_exact : hsum (q11EdgeS004G004082P07LogY ^ 2) 6 0 = q11EdgeS004G004082P07LogH6 := by
  have hBridge1 : q11EdgeS004G004082P07LogY = N3.frac (-61338553633) (488417260255) := rfl
  have hInt2 : (488417260255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (488417260255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (238551420115000402665025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-61338553633 : Int) * (-61338553633 : Int) * (238551420115000402665025 : Int) = (3762418161788417498689 : Int) * 488417260255 * 488417260255 := rfl
  have hBridge6 : (q11EdgeS004G004082P07LogY * q11EdgeS004G004082P07LogY) = N3.frac (3762418161788417498689) (238551420115000402665025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G004082P07LogY ^ 2) = (q11EdgeS004G004082P07LogY * q11EdgeS004G004082P07LogY) := pow_two q11EdgeS004G004082P07LogY
  have hBridge8 : (q11EdgeS004G004082P07LogY ^ 2) = N3.frac (3762418161788417498689) (238551420115000402665025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G004082P07LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G004082P07LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G004082P07LogH5_exact : hsum (q11EdgeS004G004082P07LogY ^ 2) 5 1 = q11EdgeS004G004082P07LogH5 := by
  have hBridge1 : q11EdgeS004G004082P07LogY = N3.frac (-61338553633) (488417260255) := rfl
  have hInt2 : (488417260255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (488417260255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (238551420115000402665025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-61338553633 : Int) * (-61338553633 : Int) * (238551420115000402665025 : Int) = (3762418161788417498689 : Int) * 488417260255 * 488417260255 := rfl
  have hBridge6 : (q11EdgeS004G004082P07LogY * q11EdgeS004G004082P07LogY) = N3.frac (3762418161788417498689) (238551420115000402665025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G004082P07LogY ^ 2) = (q11EdgeS004G004082P07LogY * q11EdgeS004G004082P07LogY) := pow_two q11EdgeS004G004082P07LogY
  have hBridge8 : (q11EdgeS004G004082P07LogY ^ 2) = N3.frac (3762418161788417498689) (238551420115000402665025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G004082P07LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G004082P07LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (238551420115000402665025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3762418161788417498689 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 238551420115000402665025 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G004082P07LogY ^ 2) * q11EdgeS004G004082P07LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G004082P07LogY ^ 2) * q11EdgeS004G004082P07LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G004082P07LogY ^ 2) * q11EdgeS004G004082P07LogH6)) = q11EdgeS004G004082P07LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G004082P07LogY ^ 2) 5 0 q11EdgeS004G004082P07LogH6 q11EdgeS004G004082P07LogH5 q11EdgeS004G004082P07LogH6_exact hBridge32
theorem q11EdgeS004G004082P07LogH4_exact : hsum (q11EdgeS004G004082P07LogY ^ 2) 4 2 = q11EdgeS004G004082P07LogH4 := by
  have hBridge1 : q11EdgeS004G004082P07LogY = N3.frac (-61338553633) (488417260255) := rfl
  have hInt2 : (488417260255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (488417260255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (238551420115000402665025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-61338553633 : Int) * (-61338553633 : Int) * (238551420115000402665025 : Int) = (3762418161788417498689 : Int) * 488417260255 * 488417260255 := rfl
  have hBridge6 : (q11EdgeS004G004082P07LogY * q11EdgeS004G004082P07LogY) = N3.frac (3762418161788417498689) (238551420115000402665025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G004082P07LogY ^ 2) = (q11EdgeS004G004082P07LogY * q11EdgeS004G004082P07LogY) := pow_two q11EdgeS004G004082P07LogY
  have hBridge8 : (q11EdgeS004G004082P07LogY ^ 2) = N3.frac (3762418161788417498689) (238551420115000402665025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G004082P07LogH4 = N3.frac (2657927384721100186803476) (23616590591385039863837475) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G004082P07LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (238551420115000402665025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2624065621265004429315275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3762418161788417498689 : Int) * (1 : Int) * (2624065621265004429315275 : Int) = (3762418161788417498689 : Int) * 238551420115000402665025 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G004082P07LogY ^ 2) * q11EdgeS004G004082P07LogH5) = N3.frac (3762418161788417498689) (2624065621265004429315275) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2624065621265004429315275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (23616590591385039863837475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2624065621265004429315275 + (3762418161788417498689 : Int) * 9) * (23616590591385039863837475 : Int) = (2657927384721100186803476 : Int) * 9 * 2624065621265004429315275 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G004082P07LogY ^ 2) * q11EdgeS004G004082P07LogH5)) = N3.frac (2657927384721100186803476) (23616590591385039863837475) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (23616590591385039863837475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (23616590591385039863837475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2657927384721100186803476 : Int) * 23616590591385039863837475 = (2657927384721100186803476 : Int) * 23616590591385039863837475 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G004082P07LogY ^ 2) * q11EdgeS004G004082P07LogH5)) = q11EdgeS004G004082P07LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G004082P07LogY ^ 2) 4 1 q11EdgeS004G004082P07LogH5 q11EdgeS004G004082P07LogH4 q11EdgeS004G004082P07LogH5_exact hBridge32
theorem q11EdgeS004G004082P07LogH3_exact : hsum (q11EdgeS004G004082P07LogY ^ 2) 3 3 = q11EdgeS004G004082P07LogH3 := by
  have hBridge1 : q11EdgeS004G004082P07LogY = N3.frac (-61338553633) (488417260255) := rfl
  have hInt2 : (488417260255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (488417260255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (238551420115000402665025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-61338553633 : Int) * (-61338553633 : Int) * (238551420115000402665025 : Int) = (3762418161788417498689 : Int) * 488417260255 * 488417260255 := rfl
  have hBridge6 : (q11EdgeS004G004082P07LogY * q11EdgeS004G004082P07LogY) = N3.frac (3762418161788417498689) (238551420115000402665025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G004082P07LogY ^ 2) = (q11EdgeS004G004082P07LogY * q11EdgeS004G004082P07LogY) := pow_two q11EdgeS004G004082P07LogY
  have hBridge8 : (q11EdgeS004G004082P07LogY ^ 2) = N3.frac (3762418161788417498689) (238551420115000402665025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G004082P07LogH3 = N3.frac (5703772863704384657920977660546082845473781312623) (39436398566946209177015497527393697161794267683125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G004082P07LogH4 = N3.frac (2657927384721100186803476) (23616590591385039863837475) := rfl
  have hInt19 : (238551420115000402665025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (23616590591385039863837475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (5633771223849458453859356789627671023113466811875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3762418161788417498689 : Int) * (2657927384721100186803476 : Int) * (5633771223849458453859356789627671023113466811875 : Int) = (10000234264989457723088695845487403194330642964 : Int) * 238551420115000402665025 * 23616590591385039863837475 := rfl
  have hBridge23 : ((q11EdgeS004G004082P07LogY ^ 2) * q11EdgeS004G004082P07LogH4) = N3.frac (10000234264989457723088695845487403194330642964) (5633771223849458453859356789627671023113466811875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (5633771223849458453859356789627671023113466811875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (39436398566946209177015497527393697161794267683125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 5633771223849458453859356789627671023113466811875 + (10000234264989457723088695845487403194330642964 : Int) * 7) * (39436398566946209177015497527393697161794267683125 : Int) = (5703772863704384657920977660546082845473781312623 : Int) * 7 * 5633771223849458453859356789627671023113466811875 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G004082P07LogY ^ 2) * q11EdgeS004G004082P07LogH4)) = N3.frac (5703772863704384657920977660546082845473781312623) (39436398566946209177015497527393697161794267683125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (39436398566946209177015497527393697161794267683125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (39436398566946209177015497527393697161794267683125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (5703772863704384657920977660546082845473781312623 : Int) * 39436398566946209177015497527393697161794267683125 = (5703772863704384657920977660546082845473781312623 : Int) * 39436398566946209177015497527393697161794267683125 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G004082P07LogY ^ 2) * q11EdgeS004G004082P07LogH4)) = q11EdgeS004G004082P07LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G004082P07LogY ^ 2) 3 2 q11EdgeS004G004082P07LogH4 q11EdgeS004G004082P07LogH3 q11EdgeS004G004082P07LogH4_exact hBridge32
theorem q11EdgeS004G004082P07LogH2_exact : hsum (q11EdgeS004G004082P07LogY ^ 2) 2 4 = q11EdgeS004G004082P07LogH2 := by
  have hBridge1 : q11EdgeS004G004082P07LogY = N3.frac (-61338553633) (488417260255) := rfl
  have hInt2 : (488417260255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (488417260255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (238551420115000402665025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-61338553633 : Int) * (-61338553633 : Int) * (238551420115000402665025 : Int) = (3762418161788417498689 : Int) * 488417260255 * 488417260255 := rfl
  have hBridge6 : (q11EdgeS004G004082P07LogY * q11EdgeS004G004082P07LogY) = N3.frac (3762418161788417498689) (238551420115000402665025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G004082P07LogY ^ 2) = (q11EdgeS004G004082P07LogY * q11EdgeS004G004082P07LogY) := pow_two q11EdgeS004G004082P07LogY
  have hBridge8 : (q11EdgeS004G004082P07LogY ^ 2) = N3.frac (3762418161788417498689) (238551420115000402665025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G004082P07LogH2 = N3.frac (271854536440907757776692158385162819651081606794033573941339301892241696) (1343944126052312139664472460268932784403000676099596009625316640317171875) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G004082P07LogH3 = N3.frac (5703772863704384657920977660546082845473781312623) (39436398566946209177015497527393697161794267683125) := rfl
  have hInt19 : (238551420115000402665025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (39436398566946209177015497527393697161794267683125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1343944126052312139664472460268932784403000676099596009625316640317171875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3762418161788417498689 : Int) * (5703772863704384657920977660546082845473781312623 : Int) * (1343944126052312139664472460268932784403000676099596009625316640317171875 : Int) = (3065711230445329843797666331376262770481471574114372016275973828807321 : Int) * 238551420115000402665025 * 39436398566946209177015497527393697161794267683125 := rfl
  have hBridge23 : ((q11EdgeS004G004082P07LogY ^ 2) * q11EdgeS004G004082P07LogH3) = N3.frac (3065711230445329843797666331376262770481471574114372016275973828807321) (1343944126052312139664472460268932784403000676099596009625316640317171875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1343944126052312139664472460268932784403000676099596009625316640317171875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1343944126052312139664472460268932784403000676099596009625316640317171875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1343944126052312139664472460268932784403000676099596009625316640317171875 + (3065711230445329843797666331376262770481471574114372016275973828807321 : Int) * 5) * (1343944126052312139664472460268932784403000676099596009625316640317171875 : Int) = (271854536440907757776692158385162819651081606794033573941339301892241696 : Int) * 5 * 1343944126052312139664472460268932784403000676099596009625316640317171875 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G004082P07LogY ^ 2) * q11EdgeS004G004082P07LogH3)) = N3.frac (271854536440907757776692158385162819651081606794033573941339301892241696) (1343944126052312139664472460268932784403000676099596009625316640317171875) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1343944126052312139664472460268932784403000676099596009625316640317171875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1343944126052312139664472460268932784403000676099596009625316640317171875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (271854536440907757776692158385162819651081606794033573941339301892241696 : Int) * 1343944126052312139664472460268932784403000676099596009625316640317171875 = (271854536440907757776692158385162819651081606794033573941339301892241696 : Int) * 1343944126052312139664472460268932784403000676099596009625316640317171875 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G004082P07LogY ^ 2) * q11EdgeS004G004082P07LogH3)) = q11EdgeS004G004082P07LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G004082P07LogY ^ 2) 2 3 q11EdgeS004G004082P07LogH3 q11EdgeS004G004082P07LogH2 q11EdgeS004G004082P07LogH3_exact hBridge32
theorem q11EdgeS004G004082P07LogH1_exact : hsum (q11EdgeS004G004082P07LogY ^ 2) 1 5 = q11EdgeS004G004082P07LogH1 := by
  have hBridge1 : q11EdgeS004G004082P07LogY = N3.frac (-61338553633) (488417260255) := rfl
  have hInt2 : (488417260255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (488417260255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (238551420115000402665025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-61338553633 : Int) * (-61338553633 : Int) * (238551420115000402665025 : Int) = (3762418161788417498689 : Int) * 488417260255 * 488417260255 := rfl
  have hBridge6 : (q11EdgeS004G004082P07LogY * q11EdgeS004G004082P07LogY) = N3.frac (3762418161788417498689) (238551420115000402665025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G004082P07LogY ^ 2) = (q11EdgeS004G004082P07LogY * q11EdgeS004G004082P07LogY) := pow_two q11EdgeS004G004082P07LogY
  have hBridge8 : (q11EdgeS004G004082P07LogY ^ 2) = N3.frac (3762418161788417498689) (238551420115000402665025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G004082P07LogH1 = N3.frac (107889423720267232809982560476351118922639507725810948490463868405188923179028662316915676527169) (320599779824992170855509240466880856333111759752190122227783810264931720480152871855020976171875) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G004082P07LogH2 = N3.frac (271854536440907757776692158385162819651081606794033573941339301892241696) (1343944126052312139664472460268932784403000676099596009625316640317171875) := rfl
  have hInt19 : (238551420115000402665025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1343944126052312139664472460268932784403000676099596009625316640317171875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (320599779824992170855509240466880856333111759752190122227783810264931720480152871855020976171875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3762418161788417498689 : Int) * (271854536440907757776692158385162819651081606794033573941339301892241696 : Int) * (320599779824992170855509240466880856333111759752190122227783810264931720480152871855020976171875 : Int) = (1022830445269842524812813654057500144935587808414241081202598316878349685644371698575351136544 : Int) * 238551420115000402665025 * 1343944126052312139664472460268932784403000676099596009625316640317171875 := rfl
  have hBridge23 : ((q11EdgeS004G004082P07LogY ^ 2) * q11EdgeS004G004082P07LogH2) = N3.frac (1022830445269842524812813654057500144935587808414241081202598316878349685644371698575351136544) (320599779824992170855509240466880856333111759752190122227783810264931720480152871855020976171875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (320599779824992170855509240466880856333111759752190122227783810264931720480152871855020976171875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (320599779824992170855509240466880856333111759752190122227783810264931720480152871855020976171875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 320599779824992170855509240466880856333111759752190122227783810264931720480152871855020976171875 + (1022830445269842524812813654057500144935587808414241081202598316878349685644371698575351136544 : Int) * 3) * (320599779824992170855509240466880856333111759752190122227783810264931720480152871855020976171875 : Int) = (107889423720267232809982560476351118922639507725810948490463868405188923179028662316915676527169 : Int) * 3 * 320599779824992170855509240466880856333111759752190122227783810264931720480152871855020976171875 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G004082P07LogY ^ 2) * q11EdgeS004G004082P07LogH2)) = N3.frac (107889423720267232809982560476351118922639507725810948490463868405188923179028662316915676527169) (320599779824992170855509240466880856333111759752190122227783810264931720480152871855020976171875) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (320599779824992170855509240466880856333111759752190122227783810264931720480152871855020976171875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (320599779824992170855509240466880856333111759752190122227783810264931720480152871855020976171875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (107889423720267232809982560476351118922639507725810948490463868405188923179028662316915676527169 : Int) * 320599779824992170855509240466880856333111759752190122227783810264931720480152871855020976171875 = (107889423720267232809982560476351118922639507725810948490463868405188923179028662316915676527169 : Int) * 320599779824992170855509240466880856333111759752190122227783810264931720480152871855020976171875 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G004082P07LogY ^ 2) * q11EdgeS004G004082P07LogH2)) = q11EdgeS004G004082P07LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G004082P07LogY ^ 2) 1 4 q11EdgeS004G004082P07LogH2 q11EdgeS004G004082P07LogH1 q11EdgeS004G004082P07LogH2_exact hBridge32
theorem q11EdgeS004G004082P07LogH0_exact : hsum (q11EdgeS004G004082P07LogY ^ 2) 0 6 = q11EdgeS004G004082P07LogH0 := by
  have hBridge1 : q11EdgeS004G004082P07LogY = N3.frac (-61338553633) (488417260255) := rfl
  have hInt2 : (488417260255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (488417260255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (238551420115000402665025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-61338553633 : Int) * (-61338553633 : Int) * (238551420115000402665025 : Int) = (3762418161788417498689 : Int) * 488417260255 * 488417260255 := rfl
  have hBridge6 : (q11EdgeS004G004082P07LogY * q11EdgeS004G004082P07LogY) = N3.frac (3762418161788417498689) (238551420115000402665025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G004082P07LogY ^ 2) = (q11EdgeS004G004082P07LogY * q11EdgeS004G004082P07LogY) := pow_two q11EdgeS004G004082P07LogY
  have hBridge8 : (q11EdgeS004G004082P07LogY ^ 2) = N3.frac (3762418161788417498689) (238551420115000402665025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G004082P07LogH0 = N3.frac (76885457893078357150738826214003754584678488172925726270996314810189486962376513377100717723638469240700462585581553316) (76479532765808337620656802009847556240670802113483341532768323857534547907674352177298718692682506896083370772451171875) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G004082P07LogH1 = N3.frac (107889423720267232809982560476351118922639507725810948490463868405188923179028662316915676527169) (320599779824992170855509240466880856333111759752190122227783810264931720480152871855020976171875) := rfl
  have hInt19 : (238551420115000402665025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (320599779824992170855509240466880856333111759752190122227783810264931720480152871855020976171875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (76479532765808337620656802009847556240670802113483341532768323857534547907674352177298718692682506896083370772451171875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3762418161788417498689 : Int) * (107889423720267232809982560476351118922639507725810948490463868405188923179028662316915676527169 : Int) * (76479532765808337620656802009847556240670802113483341532768323857534547907674352177298718692682506896083370772451171875 : Int) = (405925127270019530082024204156198344007686059442384738227990952654939054702161199801999030955962344617091813130381441 : Int) * 238551420115000402665025 * 320599779824992170855509240466880856333111759752190122227783810264931720480152871855020976171875 := rfl
  have hBridge23 : ((q11EdgeS004G004082P07LogY ^ 2) * q11EdgeS004G004082P07LogH1) = N3.frac (405925127270019530082024204156198344007686059442384738227990952654939054702161199801999030955962344617091813130381441) (76479532765808337620656802009847556240670802113483341532768323857534547907674352177298718692682506896083370772451171875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (76479532765808337620656802009847556240670802113483341532768323857534547907674352177298718692682506896083370772451171875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (76479532765808337620656802009847556240670802113483341532768323857534547907674352177298718692682506896083370772451171875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 76479532765808337620656802009847556240670802113483341532768323857534547907674352177298718692682506896083370772451171875 + (405925127270019530082024204156198344007686059442384738227990952654939054702161199801999030955962344617091813130381441 : Int) * 1) * (76479532765808337620656802009847556240670802113483341532768323857534547907674352177298718692682506896083370772451171875 : Int) = (76885457893078357150738826214003754584678488172925726270996314810189486962376513377100717723638469240700462585581553316 : Int) * 1 * 76479532765808337620656802009847556240670802113483341532768323857534547907674352177298718692682506896083370772451171875 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G004082P07LogY ^ 2) * q11EdgeS004G004082P07LogH1)) = N3.frac (76885457893078357150738826214003754584678488172925726270996314810189486962376513377100717723638469240700462585581553316) (76479532765808337620656802009847556240670802113483341532768323857534547907674352177298718692682506896083370772451171875) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (76479532765808337620656802009847556240670802113483341532768323857534547907674352177298718692682506896083370772451171875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (76479532765808337620656802009847556240670802113483341532768323857534547907674352177298718692682506896083370772451171875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (76885457893078357150738826214003754584678488172925726270996314810189486962376513377100717723638469240700462585581553316 : Int) * 76479532765808337620656802009847556240670802113483341532768323857534547907674352177298718692682506896083370772451171875 = (76885457893078357150738826214003754584678488172925726270996314810189486962376513377100717723638469240700462585581553316 : Int) * 76479532765808337620656802009847556240670802113483341532768323857534547907674352177298718692682506896083370772451171875 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G004082P07LogY ^ 2) * q11EdgeS004G004082P07LogH1)) = q11EdgeS004G004082P07LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G004082P07LogY ^ 2) 0 5 q11EdgeS004G004082P07LogH1 q11EdgeS004G004082P07LogH0 q11EdgeS004G004082P07LogH1_exact hBridge32
theorem q11EdgeS004G004082P07LogP0_exact : (q11EdgeS004G004082P07LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G004082P07LogP0 := by
  have hBridge1 : q11EdgeS004G004082P07LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G004082P07LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G004082P07LogP1_exact : (q11EdgeS004G004082P07LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G004082P07LogP1 := by
  have hBridge1 : q11EdgeS004G004082P07LogP1 = N3.frac (3762418161788417498689) (238551420115000402665025) := rfl
  have hBridge2 : q11EdgeS004G004082P07LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G004082P07LogY = N3.frac (-61338553633) (488417260255) := rfl
  have hInt4 : (488417260255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (488417260255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (238551420115000402665025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-61338553633 : Int) * (-61338553633 : Int) * (238551420115000402665025 : Int) = (3762418161788417498689 : Int) * 488417260255 * 488417260255 := rfl
  have hBridge8 : (q11EdgeS004G004082P07LogY * q11EdgeS004G004082P07LogY) = N3.frac (3762418161788417498689) (238551420115000402665025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G004082P07LogY ^ 2) = (q11EdgeS004G004082P07LogY * q11EdgeS004G004082P07LogY) := pow_two q11EdgeS004G004082P07LogY
  have hBridge10 : (q11EdgeS004G004082P07LogY ^ 2) = N3.frac (3762418161788417498689) (238551420115000402665025) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (238551420115000402665025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (238551420115000402665025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (3762418161788417498689 : Int) * (238551420115000402665025 : Int) = (3762418161788417498689 : Int) * 1 * 238551420115000402665025 := rfl
  have hBridge15 : (q11EdgeS004G004082P07LogP0 * (q11EdgeS004G004082P07LogY ^ 2)) = N3.frac (3762418161788417498689) (238551420115000402665025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (238551420115000402665025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (238551420115000402665025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3762418161788417498689 : Int) * 238551420115000402665025 = (3762418161788417498689 : Int) * 238551420115000402665025 := rfl
  have hBridge19 : (q11EdgeS004G004082P07LogP0 * (q11EdgeS004G004082P07LogY ^ 2)) = q11EdgeS004G004082P07LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G004082P07LogY ^ 2) 0 q11EdgeS004G004082P07LogP0 q11EdgeS004G004082P07LogP1 q11EdgeS004G004082P07LogP0_exact hBridge19
theorem q11EdgeS004G004082P07LogP2_exact : (q11EdgeS004G004082P07LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G004082P07LogP2 := by
  have hBridge1 : q11EdgeS004G004082P07LogP2 = N3.frac (14155790424155334552656976734097019316718721) (56906780038883418725852088784117889122358250625) := rfl
  have hBridge2 : q11EdgeS004G004082P07LogP1 = N3.frac (3762418161788417498689) (238551420115000402665025) := rfl
  have hBridge3 : q11EdgeS004G004082P07LogY = N3.frac (-61338553633) (488417260255) := rfl
  have hInt4 : (488417260255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (488417260255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (238551420115000402665025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-61338553633 : Int) * (-61338553633 : Int) * (238551420115000402665025 : Int) = (3762418161788417498689 : Int) * 488417260255 * 488417260255 := rfl
  have hBridge8 : (q11EdgeS004G004082P07LogY * q11EdgeS004G004082P07LogY) = N3.frac (3762418161788417498689) (238551420115000402665025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G004082P07LogY ^ 2) = (q11EdgeS004G004082P07LogY * q11EdgeS004G004082P07LogY) := pow_two q11EdgeS004G004082P07LogY
  have hBridge10 : (q11EdgeS004G004082P07LogY ^ 2) = N3.frac (3762418161788417498689) (238551420115000402665025) := hBridge9.trans hBridge8
  have hInt11 : (238551420115000402665025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (238551420115000402665025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (56906780038883418725852088784117889122358250625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3762418161788417498689 : Int) * (3762418161788417498689 : Int) * (56906780038883418725852088784117889122358250625 : Int) = (14155790424155334552656976734097019316718721 : Int) * 238551420115000402665025 * 238551420115000402665025 := rfl
  have hBridge15 : (q11EdgeS004G004082P07LogP1 * (q11EdgeS004G004082P07LogY ^ 2)) = N3.frac (14155790424155334552656976734097019316718721) (56906780038883418725852088784117889122358250625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (56906780038883418725852088784117889122358250625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (56906780038883418725852088784117889122358250625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (14155790424155334552656976734097019316718721 : Int) * 56906780038883418725852088784117889122358250625 = (14155790424155334552656976734097019316718721 : Int) * 56906780038883418725852088784117889122358250625 := rfl
  have hBridge19 : (q11EdgeS004G004082P07LogP1 * (q11EdgeS004G004082P07LogY ^ 2)) = q11EdgeS004G004082P07LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G004082P07LogY ^ 2) 1 q11EdgeS004G004082P07LogP1 q11EdgeS004G004082P07LogP2 q11EdgeS004G004082P07LogP1_exact hBridge19
theorem q11EdgeS004G004082P07LogP3_exact : (q11EdgeS004G004082P07LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G004082P07LogP3 := by
  have hBridge1 : q11EdgeS004G004082P07LogP3 = N3.frac (53260002986312596684125667301322881768911967047829970889799256769) (13575193192447597370348206669383159438414148243430262723488046871890625) := rfl
  have hBridge2 : q11EdgeS004G004082P07LogP2 = N3.frac (14155790424155334552656976734097019316718721) (56906780038883418725852088784117889122358250625) := rfl
  have hBridge3 : q11EdgeS004G004082P07LogY = N3.frac (-61338553633) (488417260255) := rfl
  have hInt4 : (488417260255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (488417260255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (238551420115000402665025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-61338553633 : Int) * (-61338553633 : Int) * (238551420115000402665025 : Int) = (3762418161788417498689 : Int) * 488417260255 * 488417260255 := rfl
  have hBridge8 : (q11EdgeS004G004082P07LogY * q11EdgeS004G004082P07LogY) = N3.frac (3762418161788417498689) (238551420115000402665025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G004082P07LogY ^ 2) = (q11EdgeS004G004082P07LogY * q11EdgeS004G004082P07LogY) := pow_two q11EdgeS004G004082P07LogY
  have hBridge10 : (q11EdgeS004G004082P07LogY ^ 2) = N3.frac (3762418161788417498689) (238551420115000402665025) := hBridge9.trans hBridge8
  have hInt11 : (56906780038883418725852088784117889122358250625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (238551420115000402665025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (13575193192447597370348206669383159438414148243430262723488046871890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (14155790424155334552656976734097019316718721 : Int) * (3762418161788417498689 : Int) * (13575193192447597370348206669383159438414148243430262723488046871890625 : Int) = (53260002986312596684125667301322881768911967047829970889799256769 : Int) * 56906780038883418725852088784117889122358250625 * 238551420115000402665025 := rfl
  have hBridge15 : (q11EdgeS004G004082P07LogP2 * (q11EdgeS004G004082P07LogY ^ 2)) = N3.frac (53260002986312596684125667301322881768911967047829970889799256769) (13575193192447597370348206669383159438414148243430262723488046871890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (13575193192447597370348206669383159438414148243430262723488046871890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (13575193192447597370348206669383159438414148243430262723488046871890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (53260002986312596684125667301322881768911967047829970889799256769 : Int) * 13575193192447597370348206669383159438414148243430262723488046871890625 = (53260002986312596684125667301322881768911967047829970889799256769 : Int) * 13575193192447597370348206669383159438414148243430262723488046871890625 := rfl
  have hBridge19 : (q11EdgeS004G004082P07LogP2 * (q11EdgeS004G004082P07LogY ^ 2)) = q11EdgeS004G004082P07LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G004082P07LogY ^ 2) 2 q11EdgeS004G004082P07LogP2 q11EdgeS004G004082P07LogP3 q11EdgeS004G004082P07LogP2_exact hBridge19
theorem q11EdgeS004G004082P07LogP4_exact : (q11EdgeS004G004082P07LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G004082P07LogP4 := by
  have hBridge1 : q11EdgeS004G004082P07LogP4 = N3.frac (200386402532607866522060038841891903738862173335995890896770950586290995496146231875841) (3238381614393860311671810509766473296294058179315051739674583942070017378587402746010312890625) := rfl
  have hBridge2 : q11EdgeS004G004082P07LogP3 = N3.frac (53260002986312596684125667301322881768911967047829970889799256769) (13575193192447597370348206669383159438414148243430262723488046871890625) := rfl
  have hBridge3 : q11EdgeS004G004082P07LogY = N3.frac (-61338553633) (488417260255) := rfl
  have hInt4 : (488417260255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (488417260255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (238551420115000402665025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-61338553633 : Int) * (-61338553633 : Int) * (238551420115000402665025 : Int) = (3762418161788417498689 : Int) * 488417260255 * 488417260255 := rfl
  have hBridge8 : (q11EdgeS004G004082P07LogY * q11EdgeS004G004082P07LogY) = N3.frac (3762418161788417498689) (238551420115000402665025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G004082P07LogY ^ 2) = (q11EdgeS004G004082P07LogY * q11EdgeS004G004082P07LogY) := pow_two q11EdgeS004G004082P07LogY
  have hBridge10 : (q11EdgeS004G004082P07LogY ^ 2) = N3.frac (3762418161788417498689) (238551420115000402665025) := hBridge9.trans hBridge8
  have hInt11 : (13575193192447597370348206669383159438414148243430262723488046871890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (238551420115000402665025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3238381614393860311671810509766473296294058179315051739674583942070017378587402746010312890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (53260002986312596684125667301322881768911967047829970889799256769 : Int) * (3762418161788417498689 : Int) * (3238381614393860311671810509766473296294058179315051739674583942070017378587402746010312890625 : Int) = (200386402532607866522060038841891903738862173335995890896770950586290995496146231875841 : Int) * 13575193192447597370348206669383159438414148243430262723488046871890625 * 238551420115000402665025 := rfl
  have hBridge15 : (q11EdgeS004G004082P07LogP3 * (q11EdgeS004G004082P07LogY ^ 2)) = N3.frac (200386402532607866522060038841891903738862173335995890896770950586290995496146231875841) (3238381614393860311671810509766473296294058179315051739674583942070017378587402746010312890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3238381614393860311671810509766473296294058179315051739674583942070017378587402746010312890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3238381614393860311671810509766473296294058179315051739674583942070017378587402746010312890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (200386402532607866522060038841891903738862173335995890896770950586290995496146231875841 : Int) * 3238381614393860311671810509766473296294058179315051739674583942070017378587402746010312890625 = (200386402532607866522060038841891903738862173335995890896770950586290995496146231875841 : Int) * 3238381614393860311671810509766473296294058179315051739674583942070017378587402746010312890625 := rfl
  have hBridge19 : (q11EdgeS004G004082P07LogP3 * (q11EdgeS004G004082P07LogY ^ 2)) = q11EdgeS004G004082P07LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G004082P07LogY ^ 2) 3 q11EdgeS004G004082P07LogP3 q11EdgeS004G004082P07LogP4 q11EdgeS004G004082P07LogP3_exact hBridge19
theorem q11EdgeS004G004082P07LogP5_exact : (q11EdgeS004G004082P07LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G004082P07LogP5 := by
  have hBridge1 : q11EdgeS004G004082P07LogP5 = N3.frac (753937440264128377950108386154506863889165441529594976675869831810709137053670153044336652222924161628272449) (772520532987963006269260626362096527683543455691750924573417412702369170784589415932310289825075827233165361337890625) := rfl
  have hBridge2 : q11EdgeS004G004082P07LogP4 = N3.frac (200386402532607866522060038841891903738862173335995890896770950586290995496146231875841) (3238381614393860311671810509766473296294058179315051739674583942070017378587402746010312890625) := rfl
  have hBridge3 : q11EdgeS004G004082P07LogY = N3.frac (-61338553633) (488417260255) := rfl
  have hInt4 : (488417260255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (488417260255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (238551420115000402665025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-61338553633 : Int) * (-61338553633 : Int) * (238551420115000402665025 : Int) = (3762418161788417498689 : Int) * 488417260255 * 488417260255 := rfl
  have hBridge8 : (q11EdgeS004G004082P07LogY * q11EdgeS004G004082P07LogY) = N3.frac (3762418161788417498689) (238551420115000402665025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G004082P07LogY ^ 2) = (q11EdgeS004G004082P07LogY * q11EdgeS004G004082P07LogY) := pow_two q11EdgeS004G004082P07LogY
  have hBridge10 : (q11EdgeS004G004082P07LogY ^ 2) = N3.frac (3762418161788417498689) (238551420115000402665025) := hBridge9.trans hBridge8
  have hInt11 : (3238381614393860311671810509766473296294058179315051739674583942070017378587402746010312890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (238551420115000402665025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (772520532987963006269260626362096527683543455691750924573417412702369170784589415932310289825075827233165361337890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (200386402532607866522060038841891903738862173335995890896770950586290995496146231875841 : Int) * (3762418161788417498689 : Int) * (772520532987963006269260626362096527683543455691750924573417412702369170784589415932310289825075827233165361337890625 : Int) = (753937440264128377950108386154506863889165441529594976675869831810709137053670153044336652222924161628272449 : Int) * 3238381614393860311671810509766473296294058179315051739674583942070017378587402746010312890625 * 238551420115000402665025 := rfl
  have hBridge15 : (q11EdgeS004G004082P07LogP4 * (q11EdgeS004G004082P07LogY ^ 2)) = N3.frac (753937440264128377950108386154506863889165441529594976675869831810709137053670153044336652222924161628272449) (772520532987963006269260626362096527683543455691750924573417412702369170784589415932310289825075827233165361337890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (772520532987963006269260626362096527683543455691750924573417412702369170784589415932310289825075827233165361337890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (772520532987963006269260626362096527683543455691750924573417412702369170784589415932310289825075827233165361337890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (753937440264128377950108386154506863889165441529594976675869831810709137053670153044336652222924161628272449 : Int) * 772520532987963006269260626362096527683543455691750924573417412702369170784589415932310289825075827233165361337890625 = (753937440264128377950108386154506863889165441529594976675869831810709137053670153044336652222924161628272449 : Int) * 772520532987963006269260626362096527683543455691750924573417412702369170784589415932310289825075827233165361337890625 := rfl
  have hBridge19 : (q11EdgeS004G004082P07LogP4 * (q11EdgeS004G004082P07LogY ^ 2)) = q11EdgeS004G004082P07LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G004082P07LogY ^ 2) 4 q11EdgeS004G004082P07LogP4 q11EdgeS004G004082P07LogP5 q11EdgeS004G004082P07LogP4_exact hBridge19
theorem q11EdgeS004G004082P07LogP6_exact : (q11EdgeS004G004082P07LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G004082P07LogP6 := by
  have hBridge1 : q11EdgeS004G004082P07LogP6 = N3.frac (2836627918102026716855991195222324851744129969456309355158127619354676160238921037076833967731942608098753552309851206664792319361) (184285870212275590413616499101181151374606548279839134855070649084097542643895595162650739556565854643151148345184524690505974130761962890625) := rfl
  have hBridge2 : q11EdgeS004G004082P07LogP5 = N3.frac (753937440264128377950108386154506863889165441529594976675869831810709137053670153044336652222924161628272449) (772520532987963006269260626362096527683543455691750924573417412702369170784589415932310289825075827233165361337890625) := rfl
  have hBridge3 : q11EdgeS004G004082P07LogY = N3.frac (-61338553633) (488417260255) := rfl
  have hInt4 : (488417260255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (488417260255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (238551420115000402665025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-61338553633 : Int) * (-61338553633 : Int) * (238551420115000402665025 : Int) = (3762418161788417498689 : Int) * 488417260255 * 488417260255 := rfl
  have hBridge8 : (q11EdgeS004G004082P07LogY * q11EdgeS004G004082P07LogY) = N3.frac (3762418161788417498689) (238551420115000402665025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G004082P07LogY ^ 2) = (q11EdgeS004G004082P07LogY * q11EdgeS004G004082P07LogY) := pow_two q11EdgeS004G004082P07LogY
  have hBridge10 : (q11EdgeS004G004082P07LogY ^ 2) = N3.frac (3762418161788417498689) (238551420115000402665025) := hBridge9.trans hBridge8
  have hInt11 : (772520532987963006269260626362096527683543455691750924573417412702369170784589415932310289825075827233165361337890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (238551420115000402665025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (184285870212275590413616499101181151374606548279839134855070649084097542643895595162650739556565854643151148345184524690505974130761962890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (753937440264128377950108386154506863889165441529594976675869831810709137053670153044336652222924161628272449 : Int) * (3762418161788417498689 : Int) * (184285870212275590413616499101181151374606548279839134855070649084097542643895595162650739556565854643151148345184524690505974130761962890625 : Int) = (2836627918102026716855991195222324851744129969456309355158127619354676160238921037076833967731942608098753552309851206664792319361 : Int) * 772520532987963006269260626362096527683543455691750924573417412702369170784589415932310289825075827233165361337890625 * 238551420115000402665025 := rfl
  have hBridge15 : (q11EdgeS004G004082P07LogP5 * (q11EdgeS004G004082P07LogY ^ 2)) = N3.frac (2836627918102026716855991195222324851744129969456309355158127619354676160238921037076833967731942608098753552309851206664792319361) (184285870212275590413616499101181151374606548279839134855070649084097542643895595162650739556565854643151148345184524690505974130761962890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (184285870212275590413616499101181151374606548279839134855070649084097542643895595162650739556565854643151148345184524690505974130761962890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (184285870212275590413616499101181151374606548279839134855070649084097542643895595162650739556565854643151148345184524690505974130761962890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2836627918102026716855991195222324851744129969456309355158127619354676160238921037076833967731942608098753552309851206664792319361 : Int) * 184285870212275590413616499101181151374606548279839134855070649084097542643895595162650739556565854643151148345184524690505974130761962890625 = (2836627918102026716855991195222324851744129969456309355158127619354676160238921037076833967731942608098753552309851206664792319361 : Int) * 184285870212275590413616499101181151374606548279839134855070649084097542643895595162650739556565854643151148345184524690505974130761962890625 := rfl
  have hBridge19 : (q11EdgeS004G004082P07LogP5 * (q11EdgeS004G004082P07LogY ^ 2)) = q11EdgeS004G004082P07LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G004082P07LogY ^ 2) 5 q11EdgeS004G004082P07LogP5 q11EdgeS004G004082P07LogP6 q11EdgeS004G004082P07LogP5_exact hBridge19
def q11EdgeS004G004082P07LogPositive : QI := ⟨((242245114617 : Rat) / 549755813888), ((484490229245 : Rat) / 1099511627776)⟩
theorem q11EdgeS004G004082P07LogPositive_exact : logPos q11EdgeS004G004082P07LogArgument q11EdgeS004G004082P07LogK = q11EdgeS004G004082P07LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G004082P07LogArgument q11EdgeS004G004082P07LogK q11EdgeS004G004082P07LogDown q11EdgeS004G004082P07LogUp q11EdgeS004G004082P07LogY q11EdgeS004G004082P07LogH0 q11EdgeS004G004082P07LogP6 q11EdgeS004G004082P07LogPositive
    q11EdgeS004G004082P07LogDown_exact q11EdgeS004G004082P07LogUp_exact q11EdgeS004G004082P07LogY_exact q11EdgeS004G004082P07LogH0_exact q11EdgeS004G004082P07LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G004082P07LogDown = N3.frac (213539353311) (274877906944) := rfl
  have hBridge5 : q11EdgeS004G004082P07LogUp = N3.frac (854157413245) (1099511627776) := rfl
  have hBridge6 : q11EdgeS004G004082P07LogY = N3.frac (-61338553633) (488417260255) := rfl
  have hBridge7 : q11EdgeS004G004082P07LogH0 = N3.frac (76885457893078357150738826214003754584678488172925726270996314810189486962376513377100717723638469240700462585581553316) (76479532765808337620656802009847556240670802113483341532768323857534547907674352177298718692682506896083370772451171875) := rfl
  have hBridge8 : q11EdgeS004G004082P07LogP6 = N3.frac (2836627918102026716855991195222324851744129969456309355158127619354676160238921037076833967731942608098753552309851206664792319361) (184285870212275590413616499101181151374606548279839134855070649084097542643895595162650739556565854643151148345184524690505974130761962890625) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt11 : (0 : Int) * 274877906944 < (213539353311 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 213539353310 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G004082P07LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (488417260255 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 488417260254 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-61338553633 : Int) * 1 < (0 : Int) * 488417260255 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 61338553632 rfl
  have hBridge16 : q11EdgeS004G004082P07LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS004G004082P07LogY) = N3.frac (61338553633) (488417260255) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-61338553633) (488417260255))
  have hInt18 : (488417260255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (76479532765808337620656802009847556240670802113483341532768323857534547907674352177298718692682506896083370772451171875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (37353923859058610801117240731279720949275460571640797266017157044145576828076349779168234190601945334750183942745944397951611328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-61338553633 : Int) * (76885457893078357150738826214003754584678488172925726270996314810189486962376513377100717723638469240700462585581553316 : Int) * (37353923859058610801117240731279720949275460571640797266017157044145576828076349779168234190601945334750183942745944397951611328125 : Int) = (-4716042782572349989562122557303135636255671086856360839398984548330160060934486018920834328134191917422726110793603960568914997028 : Int) * 488417260255 * 76479532765808337620656802009847556240670802113483341532768323857534547907674352177298718692682506896083370772451171875 := rfl
  have hBridge22 : (q11EdgeS004G004082P07LogY * q11EdgeS004G004082P07LogH0) = N3.frac (-4716042782572349989562122557303135636255671086856360839398984548330160060934486018920834328134191917422726110793603960568914997028) (37353923859058610801117240731279720949275460571640797266017157044145576828076349779168234190601945334750183942745944397951611328125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (37353923859058610801117240731279720949275460571640797266017157044145576828076349779168234190601945334750183942745944397951611328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (37353923859058610801117240731279720949275460571640797266017157044145576828076349779168234190601945334750183942745944397951611328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-4716042782572349989562122557303135636255671086856360839398984548330160060934486018920834328134191917422726110793603960568914997028 : Int) * (37353923859058610801117240731279720949275460571640797266017157044145576828076349779168234190601945334750183942745944397951611328125 : Int) = (-9432085565144699979124245114606271272511342173712721678797969096660320121868972037841668656268383834845452221587207921137829994056 : Int) * 1 * 37353923859058610801117240731279720949275460571640797266017157044145576828076349779168234190601945334750183942745944397951611328125 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS004G004082P07LogY * q11EdgeS004G004082P07LogH0)) = N3.frac (-9432085565144699979124245114606271272511342173712721678797969096660320121868972037841668656268383834845452221587207921137829994056) (37353923859058610801117240731279720949275460571640797266017157044145576828076349779168234190601945334750183942745944397951611328125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (488417260255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (184285870212275590413616499101181151374606548279839134855070649084097542643895595162650739556565854643151148345184524690505974130761962890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (90008399832788159138831112737263567988831757489421413298043082920119446867309515689604505317667448321290454574612102571761329694656663030605042724609375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (61338553633 : Int) * (2836627918102026716855991195222324851744129969456309355158127619354676160238921037076833967731942608098753552309851206664792319361 : Int) * (90008399832788159138831112737263567988831757489421413298043082920119446867309515689604505317667448321290454574612102571761329694656663030605042724609375 : Int) = (173994653691366297337870121065520346277656089724418483231606456175645412504161560126789361871561953034143294928807079274258130733931162788513 : Int) * 488417260255 * 184285870212275590413616499101181151374606548279839134855070649084097542643895595162650739556565854643151148345184524690505974130761962890625 := rfl
  have hBridge32 : ((-q11EdgeS004G004082P07LogY) * q11EdgeS004G004082P07LogP6) = N3.frac (173994653691366297337870121065520346277656089724418483231606456175645412504161560126789361871561953034143294928807079274258130733931162788513) (90008399832788159138831112737263567988831757489421413298043082920119446867309515689604505317667448321290454574612102571761329694656663030605042724609375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (488417260255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (488417260255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (238551420115000402665025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-61338553633 : Int) * (-61338553633 : Int) * (238551420115000402665025 : Int) = (3762418161788417498689 : Int) * 488417260255 * 488417260255 := rfl
  have hBridge37 : (q11EdgeS004G004082P07LogY * q11EdgeS004G004082P07LogY) = N3.frac (3762418161788417498689) (238551420115000402665025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS004G004082P07LogY ^ 2) = (q11EdgeS004G004082P07LogY * q11EdgeS004G004082P07LogY) := pow_two q11EdgeS004G004082P07LogY
  have hBridge39 : (q11EdgeS004G004082P07LogY ^ 2) = N3.frac (3762418161788417498689) (238551420115000402665025) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (238551420115000402665025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (238551420115000402665025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 238551420115000402665025 - (3762418161788417498689 : Int) * 1) * (238551420115000402665025 : Int) = (234789001953211985166336 : Int) * 1 * 238551420115000402665025 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS004G004082P07LogY ^ 2)) = N3.frac (234789001953211985166336) (238551420115000402665025) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (90008399832788159138831112737263567988831757489421413298043082920119446867309515689604505317667448321290454574612102571761329694656663030605042724609375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (238551420115000402665025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (88588792948531757029167146942115691663028169818318398667003450806285695415957198663971112003794406186251336688992312892703029056994209379123200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (234789001953211985166336 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (173994653691366297337870121065520346277656089724418483231606456175645412504161560126789361871561953034143294928807079274258130733931162788513 : Int) * 238551420115000402665025 * (88588792948531757029167146942115691663028169818318398667003450806285695415957198663971112003794406186251336688992312892703029056994209379123200000000000 : Int) = (173994653691366297337870121065520346277656089724418483231606456175645412504161560126789361871561953034143294928807079274258130733931162788513 : Int) * 90008399832788159138831112737263567988831757489421413298043082920119446867309515689604505317667448321290454574612102571761329694656663030605042724609375 * (234789001953211985166336 : Int) := rfl
  have hBridge50 : (((-q11EdgeS004G004082P07LogY) * q11EdgeS004G004082P07LogP6) / ((1 : Rat) - (q11EdgeS004G004082P07LogY ^ 2))) = N3.frac (173994653691366297337870121065520346277656089724418483231606456175645412504161560126789361871561953034143294928807079274258130733931162788513) (88588792948531757029167146942115691663028169818318398667003450806285695415957198663971112003794406186251336688992312892703029056994209379123200000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (88588792948531757029167146942115691663028169818318398667003450806285695415957198663971112003794406186251336688992312892703029056994209379123200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (44294396474265878514583573471057845831514084909159199333501725403142847707978599331985556001897203093125668344496156446351514528497104689561600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (173994653691366297337870121065520346277656089724418483231606456175645412504161560126789361871561953034143294928807079274258130733931162788513 : Int) * (44294396474265878514583573471057845831514084909159199333501725403142847707978599331985556001897203093125668344496156446351514528497104689561600000000000 : Int) = (173994653691366297337870121065520346277656089724418483231606456175645412504161560126789361871561953034143294928807079274258130733931162788513 : Int) * 1 * 88588792948531757029167146942115691663028169818318398667003450806285695415957198663971112003794406186251336688992312892703029056994209379123200000000000 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS004G004082P07LogY) * q11EdgeS004G004082P07LogP6) / ((1 : Rat) - (q11EdgeS004G004082P07LogY ^ 2)))) = N3.frac (173994653691366297337870121065520346277656089724418483231606456175645412504161560126789361871561953034143294928807079274258130733931162788513) (44294396474265878514583573471057845831514084909159199333501725403142847707978599331985556001897203093125668344496156446351514528497104689561600000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS004G004082P07LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS004G004082P07LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS004G004082P07LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS004G004082P07LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((854157413245 : Int) * 274877906944 - (213539353311 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge71 : (q11EdgeS004G004082P07LogUp - q11EdgeS004G004082P07LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (854157413244 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (213539353311 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 274877906944 * (854157413244 : Int) = (1 : Int) * 1099511627776 * (213539353311 : Int) := rfl
  have hBridge77 : ((q11EdgeS004G004082P07LogUp - q11EdgeS004G004082P07LogDown) / q11EdgeS004G004082P07LogDown) = N3.frac (1) (854157413244) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (37353923859058610801117240731279720949275460571640797266017157044145576828076349779168234190601945334750183942745944397951611328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (44294396474265878514583573471057845831514084909159199333501725403142847707978599331985556001897203093125668344496156446351514528497104689561600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (292343016730154798196251584908981782487992960400450715601111387660742794872658755591104669612521540414629411073674632545919995888080890951106560000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-9432085565144699979124245114606271272511342173712721678797969096660320121868972037841668656268383834845452221587207921137829994056 : Int) * 44294396474265878514583573471057845831514084909159199333501725403142847707978599331985556001897203093125668344496156446351514528497104689561600000000000 - (173994653691366297337870121065520346277656089724418483231606456175645412504161560126789361871561953034143294928807079274258130733931162788513 : Int) * 37353923859058610801117240731279720949275460571640797266017157044145576828076349779168234190601945334750183942745944397951611328125) * (292343016730154798196251584908981782487992960400450715601111387660742794872658755591104669612521540414629411073674632545919995888080890951106560000000000 : Int) = (-73818331873735749192817151870160809580897219573343847884160592257327696194579053036728644092503998351959420958815170949793238105133049731278614042780813 : Int) * 37353923859058610801117240731279720949275460571640797266017157044145576828076349779168234190601945334750183942745944397951611328125 * 44294396474265878514583573471057845831514084909159199333501725403142847707978599331985556001897203093125668344496156446351514528497104689561600000000000 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS004G004082P07LogY * q11EdgeS004G004082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS004G004082P07LogY) * q11EdgeS004G004082P07LogP6) / ((1 : Rat) - (q11EdgeS004G004082P07LogY ^ 2))))) = N3.frac (-73818331873735749192817151870160809580897219573343847884160592257327696194579053036728644092503998351959420958815170949793238105133049731278614042780813) (292343016730154798196251584908981782487992960400450715601111387660742794872658755591104669612521540414629411073674632545919995888080890951106560000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS004G004082P07LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (292343016730154798196251584908981782487992960400450715601111387660742794872658755591104669612521540414629411073674632545919995888080890951106560000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (14274561363777089755676346919383876098046531269553257597710516975622206780891540800346907695923903340558076712581769167281249799222699753472000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-73818331873735749192817151870160809580897219573343847884160592257327696194579053036728644092503998351959420958815170949793238105133049731278614042780813 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 292343016730154798196251584908981782487992960400450715601111387660742794872658755591104669612521540414629411073674632545919995888080890951106560000000000) * (14274561363777089755676346919383876098046531269553257597710516975622206780891540800346907695923903340558076712581769167281249799222699753472000000000000000000000 : Int) = (6289961227009764213830539885270398282395748865514435872191405036090153998510726689579055602888783351304390503760268988964094524141150683683947172200311775280199 : Int) * 292343016730154798196251584908981782487992960400450715601111387660742794872658755591104669612521540414629411073674632545919995888080890951106560000000000 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS004G004082P07LogY * q11EdgeS004G004082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS004G004082P07LogY) * q11EdgeS004G004082P07LogP6) / ((1 : Rat) - (q11EdgeS004G004082P07LogY ^ 2))))) + ((q11EdgeS004G004082P07LogK : Rat) * L2.lo)) = N3.frac (6289961227009764213830539885270398282395748865514435872191405036090153998510726689579055602888783351304390503760268988964094524141150683683947172200311775280199) (14274561363777089755676346919383876098046531269553257597710516975622206780891540800346907695923903340558076712581769167281249799222699753472000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (37353923859058610801117240731279720949275460571640797266017157044145576828076349779168234190601945334750183942745944397951611328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (44294396474265878514583573471057845831514084909159199333501725403142847707978599331985556001897203093125668344496156446351514528497104689561600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (1461715083650773990981257924544908912439964802002253578005556938303713974363293777955523348062607702073147055368373162729599979440404454755532800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-9432085565144699979124245114606271272511342173712721678797969096660320121868972037841668656268383834845452221587207921137829994056 : Int) * 44294396474265878514583573471057845831514084909159199333501725403142847707978599331985556001897203093125668344496156446351514528497104689561600000000000 + (173994653691366297337870121065520346277656089724418483231606456175645412504161560126789361871561953034143294928807079274258130733931162788513 : Int) * 37353923859058610801117240731279720949275460571640797266017157044145576828076349779168234190601945334750183942745944397951611328125) * (1461715083650773990981257924544908912439964802002253578005556938303713974363293777955523348062607702073147055368373162729599979440404454755532800000000000 : Int) = (-369091659357195098820455583726504619914161755012393937498991341393352454865302667958368557494151893876274015893822397283664923293564212027953613469862207 : Int) * 37353923859058610801117240731279720949275460571640797266017157044145576828076349779168234190601945334750183942745944397951611328125 * 44294396474265878514583573471057845831514084909159199333501725403142847707978599331985556001897203093125668344496156446351514528497104689561600000000000 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS004G004082P07LogY * q11EdgeS004G004082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS004G004082P07LogY) * q11EdgeS004G004082P07LogP6) / ((1 : Rat) - (q11EdgeS004G004082P07LogY ^ 2))))) = N3.frac (-369091659357195098820455583726504619914161755012393937498991341393352454865302667958368557494151893876274015893822397283664923293564212027953613469862207) (1461715083650773990981257924544908912439964802002253578005556938303713974363293777955523348062607702073147055368373162729599979440404454755532800000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (1461715083650773990981257924544908912439964802002253578005556938303713974363293777955523348062607702073147055368373162729599979440404454755532800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (854157413244 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (1461715083650773990981257924544908912439964802002253578005556938303713974363293777955523348062607702073147055368373162729599979440404454755532800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-369091659357195098820455583726504619914161755012393937498991341393352454865302667958368557494151893876274015893822397283664923293564212027953613469862207 : Int) * 854157413244 + (1 : Int) * 1461715083650773990981257924544908912439964802002253578005556938303713974363293777955523348062607702073147055368373162729599979440404454755532800000000000) * (1461715083650773990981257924544908912439964802002253578005556938303713974363293777955523348062607702073147055368373162729599979440404454755532800000000000 : Int) = (-369091659355483804086034988027966050216000629404872399599785638040638749247387987630479028567297660405013169112310591285114756172221955174142413469862207 : Int) * 1461715083650773990981257924544908912439964802002253578005556938303713974363293777955523348062607702073147055368373162729599979440404454755532800000000000 * 854157413244 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS004G004082P07LogY * q11EdgeS004G004082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS004G004082P07LogY) * q11EdgeS004G004082P07LogP6) / ((1 : Rat) - (q11EdgeS004G004082P07LogY ^ 2))))) + ((q11EdgeS004G004082P07LogUp - q11EdgeS004G004082P07LogDown) / q11EdgeS004G004082P07LogDown)) = N3.frac (-369091659355483804086034988027966050216000629404872399599785638040638749247387987630479028567297660405013169112310591285114756172221955174142413469862207) (1461715083650773990981257924544908912439964802002253578005556938303713974363293777955523348062607702073147055368373162729599979440404454755532800000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS004G004082P07LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (1461715083650773990981257924544908912439964802002253578005556938303713974363293777955523348062607702073147055368373162729599979440404454755532800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (14274561363777089755676346919383876098046531269553257597710516975622206780891540800346907695923903340558076712581769167281249799222699753472000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-369091659355483804086034988027966050216000629404872399599785638040638749247387987630479028567297660405013169112310591285114756172221955174142413469862207 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 1461715083650773990981257924544908912439964802002253578005556938303713974363293777955523348062607702073147055368373162729599979440404454755532800000000000) * (14274561363777089755676346919383876098046531269553257597710516975622206780891540800346907695923903340558076712581769167281249799222699753472000000000000000000000 : Int) = (6289961227138621068122654010333765193328041115381542793416573864683923386240344213909796871146455471741299283348431793318826764461577115763832491765568244564921 : Int) * 1461715083650773990981257924544908912439964802002253578005556938303713974363293777955523348062607702073147055368373162729599979440404454755532800000000000 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS004G004082P07LogY * q11EdgeS004G004082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS004G004082P07LogY) * q11EdgeS004G004082P07LogP6) / ((1 : Rat) - (q11EdgeS004G004082P07LogY ^ 2))))) + ((q11EdgeS004G004082P07LogUp - q11EdgeS004G004082P07LogDown) / q11EdgeS004G004082P07LogDown)) + ((q11EdgeS004G004082P07LogK : Rat) * L2.hi)) = N3.frac (6289961227138621068122654010333765193328041115381542793416573864683923386240344213909796871146455471741299283348431793318826764461577115763832491765568244564921) (14274561363777089755676346919383876098046531269553257597710516975622206780891540800346907695923903340558076712581769167281249799222699753472000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (14274561363777089755676346919383876098046531269553257597710516975622206780891540800346907695923903340558076712581769167281249799222699753472000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (484490229234 : Int) * 14274561363777089755676346919383876098046531269553257597710516975622206780891540800346907695923903340558076712581769167281249799222699753472000000000000000000000 ≤ (6289961227009764213830539885270398282395748865514435872191405036090153998510726689579055602888783351304390503760268988964094524141150683683947172200311775280199 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6270227989743469790544052598766965759875879173317520376157896533952369004178145847848533597857899676111529106159342480942438027027472226308975573031920991207424 rfl
  have hInt115 : (6289961227009764213830539885270398282395748865514435872191405036090153998510726689579055602888783351304390503760268988964094524141150683683947172200311775280199 : Int) * 1099511627776 < ((484490229234 : Int)+1) * 14274561363777089755676346919383876098046531269553257597710516975622206780891540800346907695923903340558076712581769167281249799222699753472000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8004333374033619965132294320616910338170652096235737221552620441669837776713394952498374098066003664446547606422426686338811772195227527163024426968079008792575 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS004G004082P07LogY * q11EdgeS004G004082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS004G004082P07LogY) * q11EdgeS004G004082P07LogP6) / ((1 : Rat) - (q11EdgeS004G004082P07LogY ^ 2))))) + ((q11EdgeS004G004082P07LogK : Rat) * L2.lo))) = N3.frac (484490229234) 1099511627776 := root129_rdn_cert (484490229234 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (14274561363777089755676346919383876098046531269553257597710516975622206780891540800346907695923903340558076712581769167281249799222699753472000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((484490229245 : Int)-1) * 14274561363777089755676346919383876098046531269553257597710516975622206780891540800346907695923903340558076712581769167281249799222699753472000000000000000000000 < (6289961227138621068122654010333765193328041115381542793416573864683923386240344213909796871146455471741299283348431793318826764461577115763832491765568244564921 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5204223964789826082565174791229666153742617113906127346603239331880946338051354703071209180697954825137249897710317691469226193411087674190056771191153618845695 rfl
  have hInt119 : (6289961227138621068122654010333765193328041115381542793416573864683923386240344213909796871146455471741299283348431793318826764461577115763832491765568244564921 : Int) * 1099511627776 ≤ (484490229245 : Int) * 14274561363777089755676346919383876098046531269553257597710516975622206780891540800346907695923903340558076712581769167281249799222699753472000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9070337398987263673111172128154209944303914155647130251107277643741260442840186097275698515225948515420826814871451475812023605811612079281943228808846381154304 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS004G004082P07LogY * q11EdgeS004G004082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS004G004082P07LogY) * q11EdgeS004G004082P07LogP6) / ((1 : Rat) - (q11EdgeS004G004082P07LogY ^ 2))))) + ((q11EdgeS004G004082P07LogUp - q11EdgeS004G004082P07LogDown) / q11EdgeS004G004082P07LogDown)) + ((q11EdgeS004G004082P07LogK : Rat) * L2.hi))) = N3.frac (484490229245) 1099511627776 := root129_rup_cert (484490229245 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS004G004082P07LogPositive.lo = N3.frac (242245114617) (549755813888) := rfl
  have hBridge122 : q11EdgeS004G004082P07LogPositive.hi = N3.frac (484490229245) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (484490229234 : Int) * 549755813888 = (242245114617 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS004G004082P07LogY * q11EdgeS004G004082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS004G004082P07LogY) * q11EdgeS004G004082P07LogP6) / ((1 : Rat) - (q11EdgeS004G004082P07LogY ^ 2))))) + ((q11EdgeS004G004082P07LogK : Rat) * L2.lo))) = q11EdgeS004G004082P07LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (484490229245 : Int) * 1099511627776 = (484490229245 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS004G004082P07LogY * q11EdgeS004G004082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS004G004082P07LogY) * q11EdgeS004G004082P07LogP6) / ((1 : Rat) - (q11EdgeS004G004082P07LogY ^ 2))))) + ((q11EdgeS004G004082P07LogUp - q11EdgeS004G004082P07LogDown) / q11EdgeS004G004082P07LogDown)) + ((q11EdgeS004G004082P07LogK : Rat) * L2.hi))) = q11EdgeS004G004082P07LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS004G004082P07LogValue : QI := ⟨((242245114617 : Rat) / 549755813888), ((484490229245 : Rat) / 1099511627776)⟩
theorem q11EdgeS004G004082P07LogValue_exact : logI q11EdgeS004G004082P07LogArgument = q11EdgeS004G004082P07LogValue := by
  refine q11LogI082_exact q11EdgeS004G004082P07LogArgument q11EdgeS004G004082P07LogK q11EdgeS004G004082P07LogPositive q11EdgeS004G004082P07LogValue q11EdgeS004G004082P07LogK_exact q11EdgeS004G004082P07LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G004082P07LogArgument = N3.frac (2757193903081626355725984860439218747209) (1774594886999420979674293580925000390625) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1774594886999420979674293580925000390625 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1774594886999420979674293580925000390624 rfl
  have hInt7 : (0 : Int) * 1774594886999420979674293580925000390625 < (2757193903081626355725984860439218747209 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2757193903081626355725984860439218747208 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G004082P07LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G004082P07LogPositive.lo = N3.frac (242245114617) (549755813888) := rfl
  have hBridge10 : q11EdgeS004G004082P07LogPositive.hi = N3.frac (484490229245) (1099511627776) := rfl
  have hBridge11 : q11EdgeS004G004082P07LogValue.lo = N3.frac (242245114617) (549755813888) := rfl
  have hBridge12 : q11EdgeS004G004082P07LogValue.hi = N3.frac (484490229245) (1099511627776) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (242245114617 : Int) * 549755813888 = (242245114617 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS004G004082P07LogPositive.lo = q11EdgeS004G004082P07LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (484490229245 : Int) * 1099511627776 = (484490229245 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS004G004082P07LogPositive.hi = q11EdgeS004G004082P07LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G004082P07AtanMagnitude : Rat := ((1073213670030222121 : Rat) / 582574926562500000)
def q11EdgeS004G004082P07AtanReduced : Rat := ((582574926562500000 : Rat) / 1073213670030222121)
def q11EdgeS004G004082P07AtanRatio : Rat := ((91936183094777879 : Rat) / 2729002266622944242)
def q11EdgeS004G004082P07AtanDown : Rat := ((18520487059 : Rat) / 549755813888)
def q11EdgeS004G004082P07AtanUp : Rat := ((37040974119 : Rat) / 1099511627776)
def q11EdgeS004G004082P07AtanIndex : Nat := 2
theorem q11EdgeS004G004082P07AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G004082P07AtanArgument = q11EdgeS004G004082P07AtanMagnitude := by
  have hBridge1 : q11EdgeS004G004082P07AtanArgument = N3.frac (1073213670030222121) (582574926562500000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (582574926562500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 582574926562499999 rfl
  have hInt5 : (0 : Int) * 582574926562500000 ≤ (1073213670030222121 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1073213670030222121 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS004G004082P07AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G004082P07AtanMagnitude = N3.frac (1073213670030222121) (582574926562500000) := rfl
  have hInt8 : (582574926562500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (582574926562500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1073213670030222121 : Int) * 582574926562500000 = (1073213670030222121 : Int) * 582574926562500000 := rfl
  have hBridge11 : q11EdgeS004G004082P07AtanArgument = q11EdgeS004G004082P07AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G004082P07AtanReduced_exact : q11AtanPArg082 q11EdgeS004G004082P07AtanMagnitude = q11EdgeS004G004082P07AtanReduced := by
  have hBridge1 : q11EdgeS004G004082P07AtanMagnitude = N3.frac (1073213670030222121) (582574926562500000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (582574926562500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 582574926562499999 rfl
  have hInt5 : (1 : Int) * 582574926562500000 < (1073213670030222121 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 490638743467722120 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS004G004082P07AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (582574926562500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1073213670030222121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1073213670030222121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 582574926562500000 * (1073213670030222121 : Int) = (582574926562500000 : Int) * 1 * (1073213670030222121 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS004G004082P07AtanMagnitude) = N3.frac (582574926562500000) (1073213670030222121) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS004G004082P07AtanReduced = N3.frac (582574926562500000) (1073213670030222121) := rfl
  have hInt14 : (1073213670030222121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1073213670030222121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (582574926562500000 : Int) * 1073213670030222121 = (582574926562500000 : Int) * 1073213670030222121 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS004G004082P07AtanMagnitude) = q11EdgeS004G004082P07AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS004G004082P07AtanIndex_exact : atIdx q11EdgeS004G004082P07AtanReduced = q11EdgeS004G004082P07AtanIndex := by
  have hBridge1 : q11EdgeS004G004082P07AtanReduced = N3.frac (582574926562500000) (1073213670030222121) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (1073213670030222121 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1073213670030222120 rfl
  have hInt12 : (1 : Int) * 1073213670030222121 ≤ (582574926562500000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3587385742469777879 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS004G004082P07AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt23 : 0 < (1073213670030222121 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1073213670030222120 rfl
  have hInt24 : (3 : Int) * 1073213670030222121 ≤ (582574926562500000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1440958402409333637 rfl
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS004G004082P07AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := rfl
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (1073213670030222121 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1073213670030222120 rfl
  have hInt35 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt36 : (582574926562500000 : Int) * 8 < (5 : Int) * 1073213670030222121 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 705468937651110604 rfl
  have hBridge37 : q11EdgeS004G004082P07AtanReduced < ((5 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge33] using N3.lt hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_pos hBridge37, q11EdgeS004G004082P07AtanIndex]
theorem q11EdgeS004G004082P07AtanRatio_exact : (q11EdgeS004G004082P07AtanReduced - (q11EdgeS004G004082P07AtanIndex : Rat) / 4) / (1 + q11EdgeS004G004082P07AtanReduced * ((q11EdgeS004G004082P07AtanIndex : Rat) / 4)) = q11EdgeS004G004082P07AtanRatio := by
  have hBridge1 : q11EdgeS004G004082P07AtanReduced = N3.frac (582574926562500000) (1073213670030222121) := rfl
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge3 : (q11EdgeS004G004082P07AtanIndex : Rat) = (2 : Rat) := by simp only [q11EdgeS004G004082P07AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS004G004082P07AtanIndex : Rat) = N3.frac (2) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2 : Int) * 1 * (2 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G004082P07AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (2) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (1073213670030222121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2146427340060444242 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((582574926562500000 : Int) * 2 - (1 : Int) * 1073213670030222121) * (2146427340060444242 : Int) = (91936183094777879 : Int) * 1073213670030222121 * 2 := rfl
  have hBridge16 : (q11EdgeS004G004082P07AtanReduced - ((q11EdgeS004G004082P07AtanIndex : Rat) / (4 : Rat))) = N3.frac (91936183094777879) (2146427340060444242) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (1073213670030222121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1073213670030222121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (582574926562500000 : Int) * (1 : Int) * (1073213670030222121 : Int) = (291287463281250000 : Int) * 1073213670030222121 * 2 := rfl
  have hBridge22 : (q11EdgeS004G004082P07AtanReduced * ((q11EdgeS004G004082P07AtanIndex : Rat) / (4 : Rat))) = N3.frac (291287463281250000) (1073213670030222121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1073213670030222121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1073213670030222121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1073213670030222121 + (291287463281250000 : Int) * 1) * (1073213670030222121 : Int) = (1364501133311472121 : Int) * 1 * 1073213670030222121 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G004082P07AtanReduced * ((q11EdgeS004G004082P07AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1364501133311472121) (1073213670030222121) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2146427340060444242 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1073213670030222121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2729002266622944242 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1364501133311472121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (91936183094777879 : Int) * 1073213670030222121 * (2729002266622944242 : Int) = (91936183094777879 : Int) * 2146427340060444242 * (1364501133311472121 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G004082P07AtanReduced - ((q11EdgeS004G004082P07AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G004082P07AtanReduced * ((q11EdgeS004G004082P07AtanIndex : Rat) / (4 : Rat))))) = N3.frac (91936183094777879) (2729002266622944242) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G004082P07AtanRatio = N3.frac (91936183094777879) (2729002266622944242) := rfl
  have hInt35 : (2729002266622944242 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (2729002266622944242 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (91936183094777879 : Int) * 2729002266622944242 = (91936183094777879 : Int) * 2729002266622944242 := rfl
  have hBridge38 : ((q11EdgeS004G004082P07AtanReduced - ((q11EdgeS004G004082P07AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G004082P07AtanReduced * ((q11EdgeS004G004082P07AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G004082P07AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G004082P07AtanDown_exact : rdn q11EdgeS004G004082P07AtanRatio = q11EdgeS004G004082P07AtanDown := by
  have hBridge1 : q11EdgeS004G004082P07AtanRatio = N3.frac (91936183094777879) (2729002266622944242) := rfl
  have hInt2 : 0 < (2729002266622944242 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (37040974118 : Int) * 2729002266622944242 ≤ (91936183094777879 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 107786091567638548 rfl
  have hInt4 : (91936183094777879 : Int) * 1099511627776 < ((37040974118 : Int)+1) * 2729002266622944242 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2621216175055305693 rfl
  have hBridge5 : (rdn q11EdgeS004G004082P07AtanRatio) = N3.frac (37040974118) 1099511627776 := root129_rdn_cert (37040974118 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G004082P07AtanDown = N3.frac (18520487059) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (37040974118 : Int) * 549755813888 = (18520487059 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G004082P07AtanRatio) = q11EdgeS004G004082P07AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G004082P07AtanUp_exact : rup q11EdgeS004G004082P07AtanRatio = q11EdgeS004G004082P07AtanUp := by
  have hBridge1 : q11EdgeS004G004082P07AtanRatio = N3.frac (91936183094777879) (2729002266622944242) := rfl
  have hInt2 : 0 < (2729002266622944242 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((37040974119 : Int)-1) * 2729002266622944242 < (91936183094777879 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 107786091567638547 rfl
  have hInt4 : (91936183094777879 : Int) * 1099511627776 ≤ (37040974119 : Int) * 2729002266622944242 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2621216175055305694 rfl
  have hBridge5 : (rup q11EdgeS004G004082P07AtanRatio) = N3.frac (37040974119) 1099511627776 := root129_rup_cert (37040974119 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G004082P07AtanUp = N3.frac (37040974119) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (37040974119 : Int) * 1099511627776 = (37040974119 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G004082P07AtanRatio) = q11EdgeS004G004082P07AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G004082P07AtanH0 : Rat := ((8734485580217184289773919895973355667666036868981363290445806443273659086177978301933445052832025507706836660558097649517 : Rat) / (3465 * 2 ^ 390))
def q11EdgeS004G004082P07AtanH1 : Rat := ((9630415760507634681436034107582506110196352355452030947738122877973705598214088664231388781602203 : Rat) / (3465 * 2 ^ 312))
def q11EdgeS004G004082P07AtanH2 : Rat := ((19116145353172301606411839980505077013082352859420986709515945333387087517 : Rat) / (3465 * 2 ^ 234))
def q11EdgeS004G004082P07AtanH3 : Rat := ((9035066361846121985789677539195100623496880767279 : Rat) / (693 * 2 ^ 156))
def q11EdgeS004G004082P07AtanH4 : Rat := ((3321458927972106952216655 : Rat) / (99 * 2 ^ 78))
def q11EdgeS004G004082P07AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G004082P07AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G004082P07AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G004082P07AtanP1 : Rat := ((343008440902586469481 : Rat) / (1 * 2 ^ 78))
def q11EdgeS004G004082P07AtanP2 : Rat := ((117654790530423154538233174170176144409361 : Rat) / (1 * 2 ^ 156))
def q11EdgeS004G004082P07AtanP3 : Rat := ((40356586264560840780419507803999157324881086073173960997211641 : Rat) / (1 * 2 ^ 234))
def q11EdgeS004G004082P07AtanP4 : Rat := ((13842649734757749998015465026341389018233361262028626207213372809663689135544428321 : Rat) / (1 * 2 ^ 312))
def q11EdgeS004G004082P07AtanP5 : Rat := ((4748145703479857957086386418071932089141261782637704587945424026906508634552633484890971665071858571401 : Rat) / (1 * 2 ^ 390))
def q11EdgeS004G004082P07AtanP6 : Rat := ((1628654054928940716367052439982007956097939983132582185364560908355215696539484488065119265919224367865702454567776945912881 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS004G004082P07AtanH6_exact : hsum (-q11EdgeS004G004082P07AtanDown ^ 2) 6 0 = q11EdgeS004G004082P07AtanH6 := by
  have hBridge1 : q11EdgeS004G004082P07AtanDown = N3.frac (18520487059) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (18520487059 : Int) * (18520487059 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (343008440902586469481 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G004082P07AtanDown * q11EdgeS004G004082P07AtanDown) = N3.frac (343008440902586469481) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G004082P07AtanDown ^ 2) = (q11EdgeS004G004082P07AtanDown * q11EdgeS004G004082P07AtanDown) := pow_two q11EdgeS004G004082P07AtanDown
  have hBridge8 : (q11EdgeS004G004082P07AtanDown ^ 2) = N3.frac (343008440902586469481) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G004082P07AtanDown ^ 2)) = N3.frac (-343008440902586469481) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (343008440902586469481) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G004082P07AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G004082P07AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G004082P07AtanH5_exact : hsum (-q11EdgeS004G004082P07AtanDown ^ 2) 5 1 = q11EdgeS004G004082P07AtanH5 := by
  have hBridge1 : q11EdgeS004G004082P07AtanDown = N3.frac (18520487059) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (18520487059 : Int) * (18520487059 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (343008440902586469481 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G004082P07AtanDown * q11EdgeS004G004082P07AtanDown) = N3.frac (343008440902586469481) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G004082P07AtanDown ^ 2) = (q11EdgeS004G004082P07AtanDown * q11EdgeS004G004082P07AtanDown) := pow_two q11EdgeS004G004082P07AtanDown
  have hBridge8 : (q11EdgeS004G004082P07AtanDown ^ 2) = N3.frac (343008440902586469481) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G004082P07AtanDown ^ 2)) = N3.frac (-343008440902586469481) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (343008440902586469481) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G004082P07AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G004082P07AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-343008440902586469481 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G004082P07AtanDown ^ 2)) * q11EdgeS004G004082P07AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G004082P07AtanDown ^ 2)) * q11EdgeS004G004082P07AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G004082P07AtanDown ^ 2)) * q11EdgeS004G004082P07AtanH6)) = q11EdgeS004G004082P07AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G004082P07AtanDown ^ 2) 5 0 q11EdgeS004G004082P07AtanH6 q11EdgeS004G004082P07AtanH5 q11EdgeS004G004082P07AtanH6_exact hBridge33
private theorem root158SharedFracBridge_013b779c522f4795 : q11EdgeS004G004082P07AtanH4 = N3.frac (3321458927972106952216655) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS004G004082P07AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G004082P07AtanH4_exact : hsum (-q11EdgeS004G004082P07AtanDown ^ 2) 4 2 = q11EdgeS004G004082P07AtanH4 := by
  have hBridge1 : q11EdgeS004G004082P07AtanDown = N3.frac (18520487059) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (18520487059 : Int) * (18520487059 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (343008440902586469481 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G004082P07AtanDown * q11EdgeS004G004082P07AtanDown) = N3.frac (343008440902586469481) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G004082P07AtanDown ^ 2) = (q11EdgeS004G004082P07AtanDown * q11EdgeS004G004082P07AtanDown) := pow_two q11EdgeS004G004082P07AtanDown
  have hBridge8 : (q11EdgeS004G004082P07AtanDown ^ 2) = N3.frac (343008440902586469481) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G004082P07AtanDown ^ 2)) = N3.frac (-343008440902586469481) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (343008440902586469481) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G004082P07AtanH4 = N3.frac (3321458927972106952216655) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_013b779c522f4795
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G004082P07AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-343008440902586469481 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-343008440902586469481 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G004082P07AtanDown ^ 2)) * q11EdgeS004G004082P07AtanH5) = N3.frac (-343008440902586469481) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-343008440902586469481 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3321458927972106952216655 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G004082P07AtanDown ^ 2)) * q11EdgeS004G004082P07AtanH5)) = N3.frac (3321458927972106952216655) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3321458927972106952216655 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3321458927972106952216655 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G004082P07AtanDown ^ 2)) * q11EdgeS004G004082P07AtanH5)) = q11EdgeS004G004082P07AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G004082P07AtanDown ^ 2) 4 1 q11EdgeS004G004082P07AtanH5 q11EdgeS004G004082P07AtanH4 q11EdgeS004G004082P07AtanH5_exact hBridge33
private theorem root158SharedFracBridge_66458cdfef71704f : q11EdgeS004G004082P07AtanH3 = N3.frac (9035066361846121985789677539195100623496880767279) (((693 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS004G004082P07AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G004082P07AtanH3_exact : hsum (-q11EdgeS004G004082P07AtanDown ^ 2) 3 3 = q11EdgeS004G004082P07AtanH3 := by
  have hBridge1 : q11EdgeS004G004082P07AtanDown = N3.frac (18520487059) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (18520487059 : Int) * (18520487059 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (343008440902586469481 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G004082P07AtanDown * q11EdgeS004G004082P07AtanDown) = N3.frac (343008440902586469481) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G004082P07AtanDown ^ 2) = (q11EdgeS004G004082P07AtanDown * q11EdgeS004G004082P07AtanDown) := pow_two q11EdgeS004G004082P07AtanDown
  have hBridge8 : (q11EdgeS004G004082P07AtanDown ^ 2) = N3.frac (343008440902586469481) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G004082P07AtanDown ^ 2)) = N3.frac (-343008440902586469481) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (343008440902586469481) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G004082P07AtanH3 = N3.frac (9035066361846121985789677539195100623496880767279) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_66458cdfef71704f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G004082P07AtanH4 = N3.frac (3321458927972106952216655) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_013b779c522f4795
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-343008440902586469481 : Int) * (3321458927972106952216655 : Int) * (((99 * 2 ^ 156 : Nat) : Int) : Int) = (-1139288448405688656517480462414365803457406055 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G004082P07AtanDown ^ 2)) * q11EdgeS004G004082P07AtanH4) = N3.frac (-1139288448405688656517480462414365803457406055) (((99 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 156 : Nat) : Int) + (-1139288448405688656517480462414365803457406055 : Int) * 7) * (((693 * 2 ^ 156 : Nat) : Int) : Int) = (9035066361846121985789677539195100623496880767279 : Int) * 7 * ((99 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G004082P07AtanDown ^ 2)) * q11EdgeS004G004082P07AtanH4)) = N3.frac (9035066361846121985789677539195100623496880767279) (((693 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (9035066361846121985789677539195100623496880767279 : Int) * ((693 * 2 ^ 156 : Nat) : Int) = (9035066361846121985789677539195100623496880767279 : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G004082P07AtanDown ^ 2)) * q11EdgeS004G004082P07AtanH4)) = q11EdgeS004G004082P07AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G004082P07AtanDown ^ 2) 3 2 q11EdgeS004G004082P07AtanH4 q11EdgeS004G004082P07AtanH3 q11EdgeS004G004082P07AtanH4_exact hBridge33
private theorem root158SharedFracBridge_9c1a090cd6fa8d58 : q11EdgeS004G004082P07AtanH2 = N3.frac (19116145353172301606411839980505077013082352859420986709515945333387087517) (((3465 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS004G004082P07AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G004082P07AtanH2_exact : hsum (-q11EdgeS004G004082P07AtanDown ^ 2) 2 4 = q11EdgeS004G004082P07AtanH2 := by
  have hBridge1 : q11EdgeS004G004082P07AtanDown = N3.frac (18520487059) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (18520487059 : Int) * (18520487059 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (343008440902586469481 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G004082P07AtanDown * q11EdgeS004G004082P07AtanDown) = N3.frac (343008440902586469481) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G004082P07AtanDown ^ 2) = (q11EdgeS004G004082P07AtanDown * q11EdgeS004G004082P07AtanDown) := pow_two q11EdgeS004G004082P07AtanDown
  have hBridge8 : (q11EdgeS004G004082P07AtanDown ^ 2) = N3.frac (343008440902586469481) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G004082P07AtanDown ^ 2)) = N3.frac (-343008440902586469481) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (343008440902586469481) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G004082P07AtanH2 = N3.frac (19116145353172301606411839980505077013082352859420986709515945333387087517) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_9c1a090cd6fa8d58
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G004082P07AtanH3 = N3.frac (9035066361846121985789677539195100623496880767279) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_66458cdfef71704f
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-343008440902586469481 : Int) * (9035066361846121985789677539195100623496880767279 : Int) * (((693 * 2 ^ 234 : Nat) : Int) : Int) = (-3099104026228242471460653945367508222424242287064964278914362996912199 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G004082P07AtanDown ^ 2)) * q11EdgeS004G004082P07AtanH3) = N3.frac (-3099104026228242471460653945367508222424242287064964278914362996912199) (((693 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 234 : Nat) : Int) + (-3099104026228242471460653945367508222424242287064964278914362996912199 : Int) * 5) * (((3465 * 2 ^ 234 : Nat) : Int) : Int) = (19116145353172301606411839980505077013082352859420986709515945333387087517 : Int) * 5 * ((693 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G004082P07AtanDown ^ 2)) * q11EdgeS004G004082P07AtanH3)) = N3.frac (19116145353172301606411839980505077013082352859420986709515945333387087517) (((3465 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (19116145353172301606411839980505077013082352859420986709515945333387087517 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) = (19116145353172301606411839980505077013082352859420986709515945333387087517 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G004082P07AtanDown ^ 2)) * q11EdgeS004G004082P07AtanH3)) = q11EdgeS004G004082P07AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G004082P07AtanDown ^ 2) 2 3 q11EdgeS004G004082P07AtanH3 q11EdgeS004G004082P07AtanH2 q11EdgeS004G004082P07AtanH3_exact hBridge33
private theorem root158SharedFracBridge_3402d80e18bf86ff : q11EdgeS004G004082P07AtanH1 = N3.frac (9630415760507634681436034107582506110196352355452030947738122877973705598214088664231388781602203) (((3465 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS004G004082P07AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G004082P07AtanH1_exact : hsum (-q11EdgeS004G004082P07AtanDown ^ 2) 1 5 = q11EdgeS004G004082P07AtanH1 := by
  have hBridge1 : q11EdgeS004G004082P07AtanDown = N3.frac (18520487059) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (18520487059 : Int) * (18520487059 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (343008440902586469481 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G004082P07AtanDown * q11EdgeS004G004082P07AtanDown) = N3.frac (343008440902586469481) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G004082P07AtanDown ^ 2) = (q11EdgeS004G004082P07AtanDown * q11EdgeS004G004082P07AtanDown) := pow_two q11EdgeS004G004082P07AtanDown
  have hBridge8 : (q11EdgeS004G004082P07AtanDown ^ 2) = N3.frac (343008440902586469481) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G004082P07AtanDown ^ 2)) = N3.frac (-343008440902586469481) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (343008440902586469481) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G004082P07AtanH1 = N3.frac (9630415760507634681436034107582506110196352355452030947738122877973705598214088664231388781602203) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_3402d80e18bf86ff
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G004082P07AtanH2 = N3.frac (19116145353172301606411839980505077013082352859420986709515945333387087517) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_9c1a090cd6fa8d58
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-343008440902586469481 : Int) * (19116145353172301606411839980505077013082352859420986709515945333387087517 : Int) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (-6556999213658854369630230799652844358818438774273541671381251067949805210285692317522196568677 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G004082P07AtanDown ^ 2)) * q11EdgeS004G004082P07AtanH2) = N3.frac (-6556999213658854369630230799652844358818438774273541671381251067949805210285692317522196568677) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) + (-6556999213658854369630230799652844358818438774273541671381251067949805210285692317522196568677 : Int) * 3) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (9630415760507634681436034107582506110196352355452030947738122877973705598214088664231388781602203 : Int) * 3 * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G004082P07AtanDown ^ 2)) * q11EdgeS004G004082P07AtanH2)) = N3.frac (9630415760507634681436034107582506110196352355452030947738122877973705598214088664231388781602203) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (9630415760507634681436034107582506110196352355452030947738122877973705598214088664231388781602203 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) = (9630415760507634681436034107582506110196352355452030947738122877973705598214088664231388781602203 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G004082P07AtanDown ^ 2)) * q11EdgeS004G004082P07AtanH2)) = q11EdgeS004G004082P07AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G004082P07AtanDown ^ 2) 1 4 q11EdgeS004G004082P07AtanH2 q11EdgeS004G004082P07AtanH1 q11EdgeS004G004082P07AtanH2_exact hBridge33
private theorem root158SharedFracBridge_504ed84c7ef9205c : q11EdgeS004G004082P07AtanH0 = N3.frac (8734485580217184289773919895973355667666036868981363290445806443273659086177978301933445052832025507706836660558097649517) (((3465 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS004G004082P07AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G004082P07AtanH0_exact : hsum (-q11EdgeS004G004082P07AtanDown ^ 2) 0 6 = q11EdgeS004G004082P07AtanH0 := by
  have hBridge1 : q11EdgeS004G004082P07AtanDown = N3.frac (18520487059) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (18520487059 : Int) * (18520487059 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (343008440902586469481 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G004082P07AtanDown * q11EdgeS004G004082P07AtanDown) = N3.frac (343008440902586469481) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G004082P07AtanDown ^ 2) = (q11EdgeS004G004082P07AtanDown * q11EdgeS004G004082P07AtanDown) := pow_two q11EdgeS004G004082P07AtanDown
  have hBridge8 : (q11EdgeS004G004082P07AtanDown ^ 2) = N3.frac (343008440902586469481) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G004082P07AtanDown ^ 2)) = N3.frac (-343008440902586469481) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (343008440902586469481) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G004082P07AtanH0 = N3.frac (8734485580217184289773919895973355667666036868981363290445806443273659086177978301933445052832025507706836660558097649517) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_504ed84c7ef9205c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G004082P07AtanH1 = N3.frac (9630415760507634681436034107582506110196352355452030947738122877973705598214088664231388781602203) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_3402d80e18bf86ff
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-343008440902586469481 : Int) * (9630415760507634681436034107582506110196352355452030947738122877973705598214088664231388781602203 : Int) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (-3303313895255420341080036634492129748446111637054162638407102051872173869243123253782631851253384798441162572341866643 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G004082P07AtanDown ^ 2)) * q11EdgeS004G004082P07AtanH1) = N3.frac (-3303313895255420341080036634492129748446111637054162638407102051872173869243123253782631851253384798441162572341866643) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) + (-3303313895255420341080036634492129748446111637054162638407102051872173869243123253782631851253384798441162572341866643 : Int) * 1) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (8734485580217184289773919895973355667666036868981363290445806443273659086177978301933445052832025507706836660558097649517 : Int) * 1 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G004082P07AtanDown ^ 2)) * q11EdgeS004G004082P07AtanH1)) = N3.frac (8734485580217184289773919895973355667666036868981363290445806443273659086177978301933445052832025507706836660558097649517) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8734485580217184289773919895973355667666036868981363290445806443273659086177978301933445052832025507706836660558097649517 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) = (8734485580217184289773919895973355667666036868981363290445806443273659086177978301933445052832025507706836660558097649517 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G004082P07AtanDown ^ 2)) * q11EdgeS004G004082P07AtanH1)) = q11EdgeS004G004082P07AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G004082P07AtanDown ^ 2) 0 5 q11EdgeS004G004082P07AtanH1 q11EdgeS004G004082P07AtanH0 q11EdgeS004G004082P07AtanH1_exact hBridge33
theorem q11EdgeS004G004082P07AtanP0_exact : (q11EdgeS004G004082P07AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G004082P07AtanP0 := by
  have hBridge1 : q11EdgeS004G004082P07AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G004082P07AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_d7e758913d84d225 : q11EdgeS004G004082P07AtanP1 = N3.frac (343008440902586469481) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS004G004082P07AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G004082P07AtanP1_exact : (q11EdgeS004G004082P07AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G004082P07AtanP1 := by
  have hBridge1 : q11EdgeS004G004082P07AtanP1 = N3.frac (343008440902586469481) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_d7e758913d84d225
  have hBridge2 : q11EdgeS004G004082P07AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G004082P07AtanDown = N3.frac (18520487059) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (18520487059 : Int) * (18520487059 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (343008440902586469481 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G004082P07AtanDown * q11EdgeS004G004082P07AtanDown) = N3.frac (343008440902586469481) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G004082P07AtanDown ^ 2) = (q11EdgeS004G004082P07AtanDown * q11EdgeS004G004082P07AtanDown) := pow_two q11EdgeS004G004082P07AtanDown
  have hBridge10 : (q11EdgeS004G004082P07AtanDown ^ 2) = N3.frac (343008440902586469481) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (343008440902586469481 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (343008440902586469481 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G004082P07AtanP0 * (q11EdgeS004G004082P07AtanDown ^ 2)) = N3.frac (343008440902586469481) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (343008440902586469481 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (343008440902586469481 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G004082P07AtanP0 * (q11EdgeS004G004082P07AtanDown ^ 2)) = q11EdgeS004G004082P07AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G004082P07AtanDown ^ 2) 0 q11EdgeS004G004082P07AtanP0 q11EdgeS004G004082P07AtanP1 q11EdgeS004G004082P07AtanP0_exact hBridge19
private theorem root158SharedFracBridge_ad3b51d18de1f55e : q11EdgeS004G004082P07AtanP2 = N3.frac (117654790530423154538233174170176144409361) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS004G004082P07AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G004082P07AtanP2_exact : (q11EdgeS004G004082P07AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G004082P07AtanP2 := by
  have hBridge1 : q11EdgeS004G004082P07AtanP2 = N3.frac (117654790530423154538233174170176144409361) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_ad3b51d18de1f55e
  have hBridge2 : q11EdgeS004G004082P07AtanP1 = N3.frac (343008440902586469481) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_d7e758913d84d225
  have hBridge3 : q11EdgeS004G004082P07AtanDown = N3.frac (18520487059) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (18520487059 : Int) * (18520487059 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (343008440902586469481 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G004082P07AtanDown * q11EdgeS004G004082P07AtanDown) = N3.frac (343008440902586469481) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G004082P07AtanDown ^ 2) = (q11EdgeS004G004082P07AtanDown * q11EdgeS004G004082P07AtanDown) := pow_two q11EdgeS004G004082P07AtanDown
  have hBridge10 : (q11EdgeS004G004082P07AtanDown ^ 2) = N3.frac (343008440902586469481) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (343008440902586469481 : Int) * (343008440902586469481 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (117654790530423154538233174170176144409361 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G004082P07AtanP1 * (q11EdgeS004G004082P07AtanDown ^ 2)) = N3.frac (117654790530423154538233174170176144409361) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (117654790530423154538233174170176144409361 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (117654790530423154538233174170176144409361 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G004082P07AtanP1 * (q11EdgeS004G004082P07AtanDown ^ 2)) = q11EdgeS004G004082P07AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G004082P07AtanDown ^ 2) 1 q11EdgeS004G004082P07AtanP1 q11EdgeS004G004082P07AtanP2 q11EdgeS004G004082P07AtanP1_exact hBridge19
private theorem root158SharedFracBridge_3a954c5f469543fe : q11EdgeS004G004082P07AtanP3 = N3.frac (40356586264560840780419507803999157324881086073173960997211641) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS004G004082P07AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G004082P07AtanP3_exact : (q11EdgeS004G004082P07AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G004082P07AtanP3 := by
  have hBridge1 : q11EdgeS004G004082P07AtanP3 = N3.frac (40356586264560840780419507803999157324881086073173960997211641) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_3a954c5f469543fe
  have hBridge2 : q11EdgeS004G004082P07AtanP2 = N3.frac (117654790530423154538233174170176144409361) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_ad3b51d18de1f55e
  have hBridge3 : q11EdgeS004G004082P07AtanDown = N3.frac (18520487059) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (18520487059 : Int) * (18520487059 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (343008440902586469481 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G004082P07AtanDown * q11EdgeS004G004082P07AtanDown) = N3.frac (343008440902586469481) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G004082P07AtanDown ^ 2) = (q11EdgeS004G004082P07AtanDown * q11EdgeS004G004082P07AtanDown) := pow_two q11EdgeS004G004082P07AtanDown
  have hBridge10 : (q11EdgeS004G004082P07AtanDown ^ 2) = N3.frac (343008440902586469481) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (117654790530423154538233174170176144409361 : Int) * (343008440902586469481 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (40356586264560840780419507803999157324881086073173960997211641 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G004082P07AtanP2 * (q11EdgeS004G004082P07AtanDown ^ 2)) = N3.frac (40356586264560840780419507803999157324881086073173960997211641) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (40356586264560840780419507803999157324881086073173960997211641 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (40356586264560840780419507803999157324881086073173960997211641 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G004082P07AtanP2 * (q11EdgeS004G004082P07AtanDown ^ 2)) = q11EdgeS004G004082P07AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G004082P07AtanDown ^ 2) 2 q11EdgeS004G004082P07AtanP2 q11EdgeS004G004082P07AtanP3 q11EdgeS004G004082P07AtanP2_exact hBridge19
private theorem root158SharedFracBridge_8339133559fc0d0a : q11EdgeS004G004082P07AtanP4 = N3.frac (13842649734757749998015465026341389018233361262028626207213372809663689135544428321) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS004G004082P07AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G004082P07AtanP4_exact : (q11EdgeS004G004082P07AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G004082P07AtanP4 := by
  have hBridge1 : q11EdgeS004G004082P07AtanP4 = N3.frac (13842649734757749998015465026341389018233361262028626207213372809663689135544428321) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_8339133559fc0d0a
  have hBridge2 : q11EdgeS004G004082P07AtanP3 = N3.frac (40356586264560840780419507803999157324881086073173960997211641) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_3a954c5f469543fe
  have hBridge3 : q11EdgeS004G004082P07AtanDown = N3.frac (18520487059) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (18520487059 : Int) * (18520487059 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (343008440902586469481 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G004082P07AtanDown * q11EdgeS004G004082P07AtanDown) = N3.frac (343008440902586469481) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G004082P07AtanDown ^ 2) = (q11EdgeS004G004082P07AtanDown * q11EdgeS004G004082P07AtanDown) := pow_two q11EdgeS004G004082P07AtanDown
  have hBridge10 : (q11EdgeS004G004082P07AtanDown ^ 2) = N3.frac (343008440902586469481) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (40356586264560840780419507803999157324881086073173960997211641 : Int) * (343008440902586469481 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (13842649734757749998015465026341389018233361262028626207213372809663689135544428321 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G004082P07AtanP3 * (q11EdgeS004G004082P07AtanDown ^ 2)) = N3.frac (13842649734757749998015465026341389018233361262028626207213372809663689135544428321) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (13842649734757749998015465026341389018233361262028626207213372809663689135544428321 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (13842649734757749998015465026341389018233361262028626207213372809663689135544428321 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G004082P07AtanP3 * (q11EdgeS004G004082P07AtanDown ^ 2)) = q11EdgeS004G004082P07AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G004082P07AtanDown ^ 2) 3 q11EdgeS004G004082P07AtanP3 q11EdgeS004G004082P07AtanP4 q11EdgeS004G004082P07AtanP3_exact hBridge19
private theorem root158SharedFracBridge_5a6d5f1082435597 : q11EdgeS004G004082P07AtanP5 = N3.frac (4748145703479857957086386418071932089141261782637704587945424026906508634552633484890971665071858571401) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS004G004082P07AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G004082P07AtanP5_exact : (q11EdgeS004G004082P07AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G004082P07AtanP5 := by
  have hBridge1 : q11EdgeS004G004082P07AtanP5 = N3.frac (4748145703479857957086386418071932089141261782637704587945424026906508634552633484890971665071858571401) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_5a6d5f1082435597
  have hBridge2 : q11EdgeS004G004082P07AtanP4 = N3.frac (13842649734757749998015465026341389018233361262028626207213372809663689135544428321) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_8339133559fc0d0a
  have hBridge3 : q11EdgeS004G004082P07AtanDown = N3.frac (18520487059) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (18520487059 : Int) * (18520487059 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (343008440902586469481 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G004082P07AtanDown * q11EdgeS004G004082P07AtanDown) = N3.frac (343008440902586469481) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G004082P07AtanDown ^ 2) = (q11EdgeS004G004082P07AtanDown * q11EdgeS004G004082P07AtanDown) := pow_two q11EdgeS004G004082P07AtanDown
  have hBridge10 : (q11EdgeS004G004082P07AtanDown ^ 2) = N3.frac (343008440902586469481) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (13842649734757749998015465026341389018233361262028626207213372809663689135544428321 : Int) * (343008440902586469481 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (4748145703479857957086386418071932089141261782637704587945424026906508634552633484890971665071858571401 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G004082P07AtanP4 * (q11EdgeS004G004082P07AtanDown ^ 2)) = N3.frac (4748145703479857957086386418071932089141261782637704587945424026906508634552633484890971665071858571401) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4748145703479857957086386418071932089141261782637704587945424026906508634552633484890971665071858571401 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (4748145703479857957086386418071932089141261782637704587945424026906508634552633484890971665071858571401 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G004082P07AtanP4 * (q11EdgeS004G004082P07AtanDown ^ 2)) = q11EdgeS004G004082P07AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G004082P07AtanDown ^ 2) 4 q11EdgeS004G004082P07AtanP4 q11EdgeS004G004082P07AtanP5 q11EdgeS004G004082P07AtanP4_exact hBridge19
private theorem root158SharedFracBridge_35998535ade1b0e8 : q11EdgeS004G004082P07AtanP6 = N3.frac (1628654054928940716367052439982007956097939983132582185364560908355215696539484488065119265919224367865702454567776945912881) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS004G004082P07AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G004082P07AtanP6_exact : (q11EdgeS004G004082P07AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G004082P07AtanP6 := by
  have hBridge1 : q11EdgeS004G004082P07AtanP6 = N3.frac (1628654054928940716367052439982007956097939983132582185364560908355215696539484488065119265919224367865702454567776945912881) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_35998535ade1b0e8
  have hBridge2 : q11EdgeS004G004082P07AtanP5 = N3.frac (4748145703479857957086386418071932089141261782637704587945424026906508634552633484890971665071858571401) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_5a6d5f1082435597
  have hBridge3 : q11EdgeS004G004082P07AtanDown = N3.frac (18520487059) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (18520487059 : Int) * (18520487059 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (343008440902586469481 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G004082P07AtanDown * q11EdgeS004G004082P07AtanDown) = N3.frac (343008440902586469481) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G004082P07AtanDown ^ 2) = (q11EdgeS004G004082P07AtanDown * q11EdgeS004G004082P07AtanDown) := pow_two q11EdgeS004G004082P07AtanDown
  have hBridge10 : (q11EdgeS004G004082P07AtanDown ^ 2) = N3.frac (343008440902586469481) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4748145703479857957086386418071932089141261782637704587945424026906508634552633484890971665071858571401 : Int) * (343008440902586469481 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (1628654054928940716367052439982007956097939983132582185364560908355215696539484488065119265919224367865702454567776945912881 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G004082P07AtanP5 * (q11EdgeS004G004082P07AtanDown ^ 2)) = N3.frac (1628654054928940716367052439982007956097939983132582185364560908355215696539484488065119265919224367865702454567776945912881) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1628654054928940716367052439982007956097939983132582185364560908355215696539484488065119265919224367865702454567776945912881 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (1628654054928940716367052439982007956097939983132582185364560908355215696539484488065119265919224367865702454567776945912881 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G004082P07AtanP5 * (q11EdgeS004G004082P07AtanDown ^ 2)) = q11EdgeS004G004082P07AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G004082P07AtanDown ^ 2) 5 q11EdgeS004G004082P07AtanP5 q11EdgeS004G004082P07AtanP6 q11EdgeS004G004082P07AtanP5_exact hBridge19
def q11EdgeS004G004082P07AtanSeries : QI := ⟨((635583698743251789329858709401018809856336433129946534109501102698981696558428971442280989563480869200308192832461353380042678422848474955734508458702438981 : Rat) / (45045 * 2 ^ 507)), ((635583698760417214764597570017960138452747854530251231801185889197552052207016634034509447075856310762694915383723155855053398357058223405773113361773985211 : Rat) / (45045 * 2 ^ 507))⟩
def q11EdgeS004G004082P07AtanShifted : QI := ⟨((895145043025823637580198197931048175744660365569462294487586529634868777455695357184659218088499925865662379303967828827665941266463594721835722952198922330697513661537589 : Rat) / (4295825958251953125 * 2 ^ 507)), ((179029008605492132023745565437045904290031214616781813522829527693292336440716380942980855266075184642201966024955072563860539181448333209905564493092020458453863531929743 : Rat) / (859165191650390625 * 2 ^ 507))⟩
def q11EdgeS004G004082P07AtanPositive : QI := ⟨((386434198876453593805672613954199175224847516192103112206852658016488355800121061747658938378941596399953229922258137748889197524111532400619429939979633451299186266218353 : Rat) / (859165191650390625 * 2 ^ 507)), ((1932170994383904991575892325485912189513738667496788457440340917527560675779880702684304541814992705256046028490497902469899984124527014055802078273285653830011533151789771 : Rat) / (4295825958251953125 * 2 ^ 507))⟩
def q11EdgeS004G004082P07AtanValue : QI := ⟨((590147959041 : Rat) / 549755813888), ((295073979521 : Rat) / 274877906944)⟩
private theorem root158SharedFracBridge_a96c4aa0088a8bf5 : q11EdgeS004G004082P07AtanSeries.lo = N3.frac (635583698743251789329858709401018809856336433129946534109501102698981696558428971442280989563480869200308192832461353380042678422848474955734508458702438981) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G004082P07AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_ae6fc7ef013b3cee : q11EdgeS004G004082P07AtanSeries.hi = N3.frac (635583698760417214764597570017960138452747854530251231801185889197552052207016634034509447075856310762694915383723155855053398357058223405773113361773985211) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G004082P07AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G004082P07AtanSeries_exact : atser q11EdgeS004G004082P07AtanRatio = q11EdgeS004G004082P07AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G004082P07AtanRatio q11EdgeS004G004082P07AtanDown q11EdgeS004G004082P07AtanUp q11EdgeS004G004082P07AtanH0 q11EdgeS004G004082P07AtanP6 q11EdgeS004G004082P07AtanSeries
    q11EdgeS004G004082P07AtanDown_exact q11EdgeS004G004082P07AtanUp_exact q11EdgeS004G004082P07AtanH0_exact q11EdgeS004G004082P07AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G004082P07AtanDown = N3.frac (18520487059) (549755813888) := rfl
  have hBridge5 : q11EdgeS004G004082P07AtanUp = N3.frac (37040974119) (1099511627776) := rfl
  have hBridge6 : q11EdgeS004G004082P07AtanH0 = N3.frac (8734485580217184289773919895973355667666036868981363290445806443273659086177978301933445052832025507706836660558097649517) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_504ed84c7ef9205c
  have hBridge7 : q11EdgeS004G004082P07AtanP6 = N3.frac (1628654054928940716367052439982007956097939983132582185364560908355215696539484488065119265919224367865702454567776945912881) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_35998535ade1b0e8
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt10 : (0 : Int) * 549755813888 ≤ (18520487059 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 18520487059 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS004G004082P07AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (18520487059 : Int) * (8734485580217184289773919895973355667666036868981363290445806443273659086177978301933445052832025507706836660558097649517 : Int) * (((3465 * 2 ^ 429 : Nat) : Int) : Int) = (161766927155434468048175989469077159851813140565786217332879216573468620701137012911741163780263099716242373137693023235537916100503 : Int) * 549755813888 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G004082P07AtanDown * q11EdgeS004G004082P07AtanH0) = N3.frac (161766927155434468048175989469077159851813140565786217332879216573468620701137012911741163780263099716242373137693023235537916100503) (((3465 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (18520487059 : Int) * (1628654054928940716367052439982007956097939983132582185364560908355215696539484488065119265919224367865702454567776945912881 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (30163466347899321702054184208661152543746937594165666645298289500410057282913193543741281313748574644374197759767048365178055501906979 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS004G004082P07AtanDown * q11EdgeS004G004082P07AtanP6) = N3.frac (30163466347899321702054184208661152543746937594165666645298289500410057282913193543741281313748574644374197759767048365178055501906979) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (30163466347899321702054184208661152543746937594165666645298289500410057282913193543741281313748574644374197759767048365178055501906979 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (30163466347899321702054184208661152543746937594165666645298289500410057282913193543741281313748574644374197759767048365178055501906979 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS004G004082P07AtanDown * q11EdgeS004G004082P07AtanP6) / (13 : Rat)) = N3.frac (30163466347899321702054184208661152543746937594165666645298289500410057282913193543741281313748574644374197759767048365178055501906979) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((161766927155434468048175989469077159851813140565786217332879216573468620701137012911741163780263099716242373137693023235537916100503 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (30163466347899321702054184208661152543746937594165666645298289500410057282913193543741281313748574644374197759767048365178055501906979 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (635583698743251789329858709401018809856336433129946534109501102698981696558428971442280989563480869200308192832461353380042678422848474955734508458702438981 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS004G004082P07AtanDown * q11EdgeS004G004082P07AtanH0) - ((q11EdgeS004G004082P07AtanDown * q11EdgeS004G004082P07AtanP6) / (13 : Rat))) = N3.frac (635583698743251789329858709401018809856336433129946534109501102698981696558428971442280989563480869200308192832461353380042678422848474955734508458702438981) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((161766927155434468048175989469077159851813140565786217332879216573468620701137012911741163780263099716242373137693023235537916100503 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (30163466347899321702054184208661152543746937594165666645298289500410057282913193543741281313748574644374197759767048365178055501906979 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (635583698743251789538891531191961109251571929695968321237667380226549766410346117680122686534069300458435272336738975665555868898034120126418433086917803451 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS004G004082P07AtanDown * q11EdgeS004G004082P07AtanH0) + ((q11EdgeS004G004082P07AtanDown * q11EdgeS004G004082P07AtanP6) / (13 : Rat))) = N3.frac (635583698743251789538891531191961109251571929695968321237667380226549766410346117680122686534069300458435272336738975665555868898034120126418433086917803451) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((37040974119 : Int) * 549755813888 - (18520487059 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge43 : (q11EdgeS004G004082P07AtanUp - q11EdgeS004G004082P07AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((635583698743251789538891531191961109251571929695968321237667380226549766410346117680122686534069300458435272336738975665555868898034120126418433086917803451 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 507 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (635583698760417214764597570017960138452747854530251231801185889197552052207016634034509447075856310762694915383723155855053398357058223405773113361773985211 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS004G004082P07AtanDown * q11EdgeS004G004082P07AtanH0) + ((q11EdgeS004G004082P07AtanDown * q11EdgeS004G004082P07AtanP6) / (13 : Rat))) + (q11EdgeS004G004082P07AtanUp - q11EdgeS004G004082P07AtanDown)) = N3.frac (635583698760417214764597570017960138452747854530251231801185889197552052207016634034509447075856310762694915383723155855053398357058223405773113361773985211) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS004G004082P07AtanSeries.lo = N3.frac (635583698743251789329858709401018809856336433129946534109501102698981696558428971442280989563480869200308192832461353380042678422848474955734508458702438981) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_a96c4aa0088a8bf5
  have hBridge52 : q11EdgeS004G004082P07AtanSeries.hi = N3.frac (635583698760417214764597570017960138452747854530251231801185889197552052207016634034509447075856310762694915383723155855053398357058223405773113361773985211) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_ae6fc7ef013b3cee
  have hInt53 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (635583698743251789329858709401018809856336433129946534109501102698981696558428971442280989563480869200308192832461353380042678422848474955734508458702438981 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (635583698743251789329858709401018809856336433129946534109501102698981696558428971442280989563480869200308192832461353380042678422848474955734508458702438981 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS004G004082P07AtanDown * q11EdgeS004G004082P07AtanH0) - ((q11EdgeS004G004082P07AtanDown * q11EdgeS004G004082P07AtanP6) / (13 : Rat))) = q11EdgeS004G004082P07AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (635583698760417214764597570017960138452747854530251231801185889197552052207016634034509447075856310762694915383723155855053398357058223405773113361773985211 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (635583698760417214764597570017960138452747854530251231801185889197552052207016634034509447075856310762694915383723155855053398357058223405773113361773985211 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS004G004082P07AtanDown * q11EdgeS004G004082P07AtanH0) + ((q11EdgeS004G004082P07AtanDown * q11EdgeS004G004082P07AtanP6) / (13 : Rat))) + (q11EdgeS004G004082P07AtanUp - q11EdgeS004G004082P07AtanDown)) = q11EdgeS004G004082P07AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_3a9e694830a79b3e : q11EdgeS004G004082P07AtanShifted.lo = N3.frac (895145043025823637580198197931048175744660365569462294487586529634868777455695357184659218088499925865662379303967828827665941266463594721835722952198922330697513661537589) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G004082P07AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_7a0112058775f7a7 : q11EdgeS004G004082P07AtanShifted.hi = N3.frac (179029008605492132023745565437045904290031214616781813522829527693292336440716380942980855266075184642201966024955072563860539181448333209905564493092020458453863531929743) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G004082P07AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G004082P07AtanShifted_exact : atanS q11EdgeS004G004082P07AtanReduced = q11EdgeS004G004082P07AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G004082P07AtanReduced q11EdgeS004G004082P07AtanRatio q11EdgeS004G004082P07AtanIndex q11EdgeS004G004082P07AtanSeries q11EdgeS004G004082P07AtanShifted
    q11EdgeS004G004082P07AtanIndex_exact q11EdgeS004G004082P07AtanRatio_exact q11EdgeS004G004082P07AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 2).lo = N3.frac (463647609000806116214) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 2).hi = N3.frac (463647609000806116215) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS004G004082P07AtanSeries.lo = N3.frac (635583698743251789329858709401018809856336433129946534109501102698981696558428971442280989563480869200308192832461353380042678422848474955734508458702438981) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_a96c4aa0088a8bf5
  have hBridge9 : q11EdgeS004G004082P07AtanSeries.hi = N3.frac (635583698760417214764597570017960138452747854530251231801185889197552052207016634034509447075856310762694915383723155855053398357058223405773113361773985211) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_ae6fc7ef013b3cee
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((463647609000806116214 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (635583698743251789329858709401018809856336433129946534109501102698981696558428971442280989563480869200308192832461353380042678422848474955734508458702438981 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) = (895145043025823637580198197931048175744660365569462294487586529634868777455695357184659218088499925865662379303967828827665941266463594721835722952198922330697513661537589 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 2).lo + q11EdgeS004G004082P07AtanSeries.lo) = N3.frac (895145043025823637580198197931048175744660365569462294487586529634868777455695357184659218088499925865662379303967828827665941266463594721835722952198922330697513661537589) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt18 : ((463647609000806116215 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (635583698760417214764597570017960138452747854530251231801185889197552052207016634034509447075856310762694915383723155855053398357058223405773113361773985211 : Int) * 1000000000000000000000) * (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) = (179029008605492132023745565437045904290031214616781813522829527693292336440716380942980855266075184642201966024955072563860539181448333209905564493092020458453863531929743 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 2).hi + q11EdgeS004G004082P07AtanSeries.hi) = N3.frac (179029008605492132023745565437045904290031214616781813522829527693292336440716380942980855266075184642201966024955072563860539181448333209905564493092020458453863531929743) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS004G004082P07AtanShifted.lo = N3.frac (895145043025823637580198197931048175744660365569462294487586529634868777455695357184659218088499925865662379303967828827665941266463594721835722952198922330697513661537589) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_3a9e694830a79b3e
  have hBridge21 : q11EdgeS004G004082P07AtanShifted.hi = N3.frac (179029008605492132023745565437045904290031214616781813522829527693292336440716380942980855266075184642201966024955072563860539181448333209905564493092020458453863531929743) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_7a0112058775f7a7
  have hInt22 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (895145043025823637580198197931048175744660365569462294487586529634868777455695357184659218088499925865662379303967828827665941266463594721835722952198922330697513661537589 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (895145043025823637580198197931048175744660365569462294487586529634868777455695357184659218088499925865662379303967828827665941266463594721835722952198922330697513661537589 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 2).lo + q11EdgeS004G004082P07AtanSeries.lo) = q11EdgeS004G004082P07AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt27 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt28 : (179029008605492132023745565437045904290031214616781813522829527693292336440716380942980855266075184642201966024955072563860539181448333209905564493092020458453863531929743 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) = (179029008605492132023745565437045904290031214616781813522829527693292336440716380942980855266075184642201966024955072563860539181448333209905564493092020458453863531929743 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 2).hi + q11EdgeS004G004082P07AtanSeries.hi) = q11EdgeS004G004082P07AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS004G004082P07AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_d79f41dbf9f2bad6 : q11EdgeS004G004082P07AtanPositive.lo = N3.frac (386434198876453593805672613954199175224847516192103112206852658016488355800121061747658938378941596399953229922258137748889197524111532400619429939979633451299186266218353) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G004082P07AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_613f06976ead0722 : q11EdgeS004G004082P07AtanPositive.hi = N3.frac (1932170994383904991575892325485912189513738667496788457440340917527560675779880702684304541814992705256046028490497902469899984124527014055802078273285653830011533151789771) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G004082P07AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G004082P07AtanPositive_exact : atanP q11EdgeS004G004082P07AtanMagnitude = q11EdgeS004G004082P07AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G004082P07AtanMagnitude q11EdgeS004G004082P07AtanReduced q11EdgeS004G004082P07AtanShifted q11EdgeS004G004082P07AtanPositive
    q11EdgeS004G004082P07AtanReduced_exact q11EdgeS004G004082P07AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G004082P07AtanMagnitude = N3.frac (1073213670030222121) (582574926562500000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (582574926562500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 582574926562499999 rfl
  have hInt7 : (1 : Int) * 582574926562500000 < (1073213670030222121 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 490638743467722120 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS004G004082P07AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS004G004082P07AtanShifted.lo = N3.frac (895145043025823637580198197931048175744660365569462294487586529634868777455695357184659218088499925865662379303967828827665941266463594721835722952198922330697513661537589) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_3a9e694830a79b3e
  have hBridge24 : q11EdgeS004G004082P07AtanShifted.hi = N3.frac (179029008605492132023745565437045904290031214616781813522829527693292336440716380942980855266075184642201966024955072563860539181448333209905564493092020458453863531929743) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_7a0112058775f7a7
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt32 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) - (179029008605492132023745565437045904290031214616781813522829527693292336440716380942980855266075184642201966024955072563860539181448333209905564493092020458453863531929743 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) = (386434198876453593805672613954199175224847516192103112206852658016488355800121061747658938378941596399953229922258137748889197524111532400619429939979633451299186266218353 : Int) * 100000000000000000000 * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G004082P07AtanShifted.hi) = N3.frac (386434198876453593805672613954199175224847516192103112206852658016488355800121061747658938378941596399953229922258137748889197524111532400619429939979633451299186266218353) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) - (895145043025823637580198197931048175744660365569462294487586529634868777455695357184659218088499925865662379303967828827665941266463594721835722952198922330697513661537589 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) = (1932170994383904991575892325485912189513738667496788457440340917527560675779880702684304541814992705256046028490497902469899984124527014055802078273285653830011533151789771 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G004082P07AtanShifted.lo) = N3.frac (1932170994383904991575892325485912189513738667496788457440340917527560675779880702684304541814992705256046028490497902469899984124527014055802078273285653830011533151789771) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS004G004082P07AtanPositive.lo = N3.frac (386434198876453593805672613954199175224847516192103112206852658016488355800121061747658938378941596399953229922258137748889197524111532400619429939979633451299186266218353) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_d79f41dbf9f2bad6
  have hBridge46 : q11EdgeS004G004082P07AtanPositive.hi = N3.frac (1932170994383904991575892325485912189513738667496788457440340917527560675779880702684304541814992705256046028490497902469899984124527014055802078273285653830011533151789771) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_613f06976ead0722
  have hInt47 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (386434198876453593805672613954199175224847516192103112206852658016488355800121061747658938378941596399953229922258137748889197524111532400619429939979633451299186266218353 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) = (386434198876453593805672613954199175224847516192103112206852658016488355800121061747658938378941596399953229922258137748889197524111532400619429939979633451299186266218353 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G004082P07AtanShifted.hi) = q11EdgeS004G004082P07AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (1932170994383904991575892325485912189513738667496788457440340917527560675779880702684304541814992705256046028490497902469899984124527014055802078273285653830011533151789771 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (1932170994383904991575892325485912189513738667496788457440340917527560675779880702684304541814992705256046028490497902469899984124527014055802078273285653830011533151789771 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G004082P07AtanShifted.lo) = q11EdgeS004G004082P07AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS004G004082P07AtanValue_exact : atanI q11EdgeS004G004082P07AtanArgument = q11EdgeS004G004082P07AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G004082P07AtanArgument q11EdgeS004G004082P07AtanMagnitude q11EdgeS004G004082P07AtanPositive q11EdgeS004G004082P07AtanValue
    q11EdgeS004G004082P07AtanMagnitude_exact q11EdgeS004G004082P07AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G004082P07AtanArgument = N3.frac (1073213670030222121) (582574926562500000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (582574926562500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 582574926562499999 rfl
  have hInt7 : (0 : Int) * 582574926562500000 ≤ (1073213670030222121 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1073213670030222121 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS004G004082P07AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G004082P07AtanPositive.lo = N3.frac (386434198876453593805672613954199175224847516192103112206852658016488355800121061747658938378941596399953229922258137748889197524111532400619429939979633451299186266218353) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_d79f41dbf9f2bad6
  have hBridge10 : q11EdgeS004G004082P07AtanPositive.hi = N3.frac (1932170994383904991575892325485912189513738667496788457440340917527560675779880702684304541814992705256046028490497902469899984124527014055802078273285653830011533151789771) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_613f06976ead0722
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1180295918082 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) ≤ (386434198876453593805672613954199175224847516192103112206852658016488355800121061747658938378941596399953229922258137748889197524111532400619429939979633451299186266218353 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 234440960451002407620495367274261648325709705075555964301372643584925664674209260135485252924962669434957941687287635601930341017564060161233324007222713553964986875772928 rfl
  have hInt13 : (386434198876453593805672613954199175224847516192103112206852658016488355800121061747658938378941596399953229922258137748889197524111532400619429939979633451299186266218353 : Int) * 1099511627776 < ((1180295918082 : Int)+1) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 125544097978396299739719793598783282854951039465483716954181213045666002462139776301811869411024519917731732840363593398582821387488204316518588896252486446035013124227071 rfl
  have hBridge14 : (rdn q11EdgeS004G004082P07AtanPositive.lo) = N3.frac (1180295918082) 1099511627776 := root129_rdn_cert (1180295918082 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((1180295918084 : Int)-1) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) < (1932170994383904991575892325485912189513738667496788457440340917527560675779880702684304541814992705256046028490497902469899984124527014055802078273285653830011533151789771 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1172204836047924779390787370513367151743294798269213866827864238410082167050247064472660561842850241124587379473634893691041413748161937960495892354221616577758799956279295 rfl
  have hInt17 : (1932170994383904991575892325485912189513738667496788457440340917527560675779880702684304541814992705256046028490497902469899984124527014055802078273285653830011533151789771 : Int) * 1099511627776 ≤ (1180295918084 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 627720456099068757410288433851857504160008924435984539449905044742876168631498117713825049837085705638860993164621251311524398277099384428263672163154383422241200043720704 rfl
  have hBridge18 : (rup q11EdgeS004G004082P07AtanPositive.hi) = N3.frac (1180295918084) 1099511627776 := root129_rup_cert (1180295918084 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS004G004082P07AtanValue.lo = N3.frac (590147959041) (549755813888) := rfl
  have hBridge20 : q11EdgeS004G004082P07AtanValue.hi = N3.frac (295073979521) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1180295918082 : Int) * 549755813888 = (590147959041 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS004G004082P07AtanPositive.lo) = q11EdgeS004G004082P07AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1180295918084 : Int) * 274877906944 = (295073979521 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS004G004082P07AtanPositive.hi) = q11EdgeS004G004082P07AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS004G004082P07 : EV := ⟨⟨((-118620867951 : Rat) / 549755813888), ((-118620867947 : Rat) / 549755813888)⟩, ⟨((242245114617 : Rat) / 1099511627776), ((484490229245 : Rat) / 2199023255552)⟩, ⟨((590147959041 : Rat) / 549755813888), ((295073979521 : Rat) / 274877906944)⟩⟩
theorem q11EdgeS004G004082P07AtU_exact : edge q11EdgeS004G004082P07U q11EdgeS004G004082Y = q11EdgeS004G004082P07 := by
  refine q11Edge082_exact q11EdgeS004G004082P07U q11EdgeS004G004082Y q11EdgeS004G004082P07LogArgument q11EdgeS004G004082P07AtanArgument q11EdgeS004G004082P07LogValue q11EdgeS004G004082P07AtanValue q11EdgeS004G004082P07
    q11EdgeS004G004082P07LogArgument_exact q11EdgeS004G004082P07AtanArgument_exact q11EdgeS004G004082P07LogValue_exact q11EdgeS004G004082P07AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G004082P07U = N3.frac (46148187811299551203) (42125940784740000625) := rfl
  have hBridge5 : q11EdgeS004G004082Y = N3.frac (40081154947500000) (67401505255584001) := rfl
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
  have hInt17 : 0 < (42125940784740000625 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 42125940784740000624 rfl
  have hInt18 : (0 : Int) * 42125940784740000625 ≤ (46148187811299551203 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 46148187811299551203 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS004G004082P07U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (67401505255584001 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 67401505255584000 rfl
  have hInt22 : (0 : Int) * 67401505255584001 ≤ (40081154947500000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 40081154947500000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G004082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G004082P07LogValue.lo = N3.frac (242245114617) (549755813888) := rfl
  have hBridge25 : q11EdgeS004G004082P07LogValue.hi = N3.frac (484490229245) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (242245114617 : Int) * (1099511627776 : Int) = (242245114617 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G004082P07LogValue.lo) = N3.frac (242245114617) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (484490229245 : Int) * (2199023255552 : Int) = (484490229245 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G004082P07LogValue.hi) = N3.frac (484490229245) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G004082P07AtanValue.lo = N3.frac (590147959041) (549755813888) := rfl
  have hBridge37 : q11EdgeS004G004082P07AtanValue.hi = N3.frac (295073979521) (274877906944) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((242245114617 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-857266513159 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G004082P07LogValue.lo) - (1 : Rat)) = N3.frac (-857266513159) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (42125940784740000625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (458593680433909553545871360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (46148187811299551203 : Int) * (-857266513159 : Int) * (458593680433909553545871360000 : Int) = (-391696000530687426933241522577 : Int) * 42125940784740000625 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS004G004082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G004082P07LogValue.lo) - (1 : Rat))) = N3.frac (-391696000530687426933241522577) (458593680433909553545871360000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (67401505255584001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (1157949043095621622703325184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (40081154947500000 : Int) * (590147959041 : Int) * (1157949043095621622703325184 : Int) = (739181618383537640792109375 : Int) * 67401505255584001 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS004G004082Y * q11EdgeS004G004082P07AtanValue.lo) = N3.frac (739181618383537640792109375) (1157949043095621622703325184) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (458593680433909553545871360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (1157949043095621622703325184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (46317961723824864908133007360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-391696000530687426933241522577 : Int) * 1157949043095621622703325184 + (739181618383537640792109375 : Int) * 458593680433909553545871360000) * (46317961723824864908133007360000 : Int) = (-9994031318257924488573018780277 : Int) * 458593680433909553545871360000 * 1157949043095621622703325184 := rfl
  have hBridge57 : ((q11EdgeS004G004082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G004082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS004G004082Y * q11EdgeS004G004082P07AtanValue.lo)) = N3.frac (-9994031318257924488573018780277) (46317961723824864908133007360000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((484490229245 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1714533026307 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G004082P07LogValue.hi) - (1 : Rat)) = N3.frac (-1714533026307) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (42125940784740000625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (92635923447649729816266014720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (46148187811299551203 : Int) * (-1714533026307 : Int) * (92635923447649729816266014720000 : Int) = (-79122592106691230174590492497321 : Int) * 42125940784740000625 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS004G004082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G004082P07LogValue.hi) - (1 : Rat))) = N3.frac (-79122592106691230174590492497321) (92635923447649729816266014720000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (67401505255584001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (578974521547810811351662592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (40081154947500000 : Int) * (295073979521 : Int) * (578974521547810811351662592 : Int) = (369590809192395088442109375 : Int) * 67401505255584001 * 274877906944 := rfl
  have hBridge72 : (q11EdgeS004G004082Y * q11EdgeS004G004082P07AtanValue.hi) = N3.frac (369590809192395088442109375) (578974521547810811351662592) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (92635923447649729816266014720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (578974521547810811351662592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (92635923447649729816266014720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-79122592106691230174590492497321 : Int) * 578974521547810811351662592 + (369590809192395088442109375 : Int) * 92635923447649729816266014720000) * (92635923447649729816266014720000 : Int) = (-19988062635908016023852992497321 : Int) * 92635923447649729816266014720000 * 578974521547810811351662592 := rfl
  have hBridge77 : ((q11EdgeS004G004082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G004082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS004G004082Y * q11EdgeS004G004082P07AtanValue.hi)) = N3.frac (-19988062635908016023852992497321) (92635923447649729816266014720000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (46317961723824864908133007360000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-237241735902 : Int) * 46317961723824864908133007360000 ≤ (-9994031318257924488573018780277 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 20509598793906233453559884546048 rfl
  have hInt80 : (-9994031318257924488573018780277 : Int) * 1099511627776 < ((-237241735902 : Int)+1) * 46317961723824864908133007360000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25808362929918631454573122813951 rfl
  have hBridge81 : (rdn ((q11EdgeS004G004082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G004082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS004G004082Y * q11EdgeS004G004082P07AtanValue.lo))) = N3.frac (-237241735902) 1099511627776 := root129_rdn_cert (-237241735902 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (92635923447649729816266014720000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-237241735894 : Int)-1) * 92635923447649729816266014720000 < (-19988062635908016023852992497321 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 60887133345393715208294345211903 rfl
  have hInt84 : (-19988062635908016023852992497321 : Int) * 1099511627776 ≤ (-237241735894 : Int) * 92635923447649729816266014720000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 31748790102256014607971669508096 rfl
  have hBridge85 : (rup ((q11EdgeS004G004082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G004082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS004G004082Y * q11EdgeS004G004082P07AtanValue.hi))) = N3.frac (-237241735894) 1099511627776 := root129_rup_cert (-237241735894 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G004082P07.g.lo = N3.frac (-118620867951) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-237241735902 : Int) * 549755813888 = (-118620867951 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G004082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G004082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS004G004082Y * q11EdgeS004G004082P07AtanValue.lo))) = q11EdgeS004G004082P07.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G004082P07.g.hi = N3.frac (-118620867947) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-237241735894 : Int) * 549755813888 = (-118620867947 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G004082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G004082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS004G004082Y * q11EdgeS004G004082P07AtanValue.hi))) = q11EdgeS004G004082P07.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G004082P07.l.lo = N3.frac (242245114617) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (242245114617 : Int) * 1099511627776 = (242245114617 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G004082P07LogValue.lo) = q11EdgeS004G004082P07.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G004082P07.l.hi = N3.frac (484490229245) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (484490229245 : Int) * 2199023255552 = (484490229245 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G004082P07LogValue.hi) = q11EdgeS004G004082P07.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G004082P07.a.lo = N3.frac (590147959041) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (590147959041 : Int) * 549755813888 = (590147959041 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS004G004082P07AtanValue.lo = q11EdgeS004G004082P07.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G004082P07.a.hi = N3.frac (295073979521) (274877906944) := rfl
  have hInt112 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (295073979521 : Int) * 274877906944 = (295073979521 : Int) * 274877906944 := rfl
  have hBridge115 : q11EdgeS004G004082P07AtanValue.hi = q11EdgeS004G004082P07.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G004082P07_exact : edge (q11EdgeS004G004082X - pinnedEdge 7) q11EdgeS004G004082Y = q11EdgeS004G004082P07 := by
  rw [q11EdgeS004G004082P07U_exact]
  exact q11EdgeS004G004082P07AtU_exact

end Li2Lean.P0.Q11Data
end
