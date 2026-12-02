/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S001G034.Coordinates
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
def q11EdgeS001G034082P03U : Rat := ((88943169934928331951 : Rat) / 50163609475066651250)
def q11EdgeS001G034082P03LogArgument : Rat := ((7953786700483390428309021322679247466401 : Rat) / 2516387715566996710177045629889126562500)
def q11EdgeS001G034082P03AtanArgument : Rat := ((29647723311642777317 : Rat) / 2183249932500000000)
theorem q11EdgeS001G034082P03U_exact : q11EdgeS001G034082X - pinnedEdge 3 = q11EdgeS001G034082P03U := by
  have hBridge1 : q11EdgeS001G034082X = N3.frac (481181703427379955929) (200654437900266605000) := rfl
  have hBridge2 : pinnedEdge 3 = N3.frac (20) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (200654437900266605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (50163609475066651250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((481181703427379955929 : Int) * 32 - (20 : Int) * 200654437900266605000) * (50163609475066651250 : Int) = (88943169934928331951 : Int) * 200654437900266605000 * 32 := rfl
  have hBridge7 : (q11EdgeS001G034082X - pinnedEdge 3) = N3.frac (88943169934928331951) (50163609475066651250) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS001G034082P03U = N3.frac (88943169934928331951) (50163609475066651250) := rfl
  have hInt9 : (50163609475066651250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (50163609475066651250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (88943169934928331951 : Int) * 50163609475066651250 = (88943169934928331951 : Int) * 50163609475066651250 := rfl
  have hBridge12 : (q11EdgeS001G034082X - pinnedEdge 3) = q11EdgeS001G034082P03U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS001G034082P03LogArgument_exact : q11EdgeS001G034082P03U ^ 2 + q11EdgeS001G034082Y ^ 2 = q11EdgeS001G034082P03LogArgument := by
  have hBridge1 : q11EdgeS001G034082P03U = N3.frac (88943169934928331951) (50163609475066651250) := rfl
  have hInt2 : (50163609475066651250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (50163609475066651250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2516387715566996710177045629889126562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (88943169934928331951 : Int) * (88943169934928331951 : Int) * (2516387715566996710177045629889126562500 : Int) = (7910887478073539137302771322679247466401 : Int) * 50163609475066651250 * 50163609475066651250 := rfl
  have hBridge6 : (q11EdgeS001G034082P03U * q11EdgeS001G034082P03U) = N3.frac (7910887478073539137302771322679247466401) (2516387715566996710177045629889126562500) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G034082P03U ^ 2) = (q11EdgeS001G034082P03U * q11EdgeS001G034082P03U) := pow_two q11EdgeS001G034082P03U
  have hBridge8 : (q11EdgeS001G034082P03U ^ 2) = N3.frac (7910887478073539137302771322679247466401) (2516387715566996710177045629889126562500) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G034082Y = N3.frac (5239799838000000) (40130887580053321) := rfl
  have hInt10 : (40130887580053321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (40130887580053321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1610488137962877894513309203129041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5239799838000000 : Int) * (5239799838000000 : Int) * (1610488137962877894513309203129041 : Int) = (27455502342304826244000000000000 : Int) * 40130887580053321 * 40130887580053321 := rfl
  have hBridge14 : (q11EdgeS001G034082Y * q11EdgeS001G034082Y) = N3.frac (27455502342304826244000000000000) (1610488137962877894513309203129041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS001G034082Y ^ 2) = (q11EdgeS001G034082Y * q11EdgeS001G034082Y) := pow_two q11EdgeS001G034082Y
  have hBridge16 : (q11EdgeS001G034082Y ^ 2) = N3.frac (27455502342304826244000000000000) (1610488137962877894513309203129041) := hBridge15.trans hBridge14
  have hInt17 : (2516387715566996710177045629889126562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1610488137962877894513309203129041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2516387715566996710177045629889126562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((7910887478073539137302771322679247466401 : Int) * 1610488137962877894513309203129041 + (27455502342304826244000000000000 : Int) * 2516387715566996710177045629889126562500) * (2516387715566996710177045629889126562500 : Int) = (7953786700483390428309021322679247466401 : Int) * 2516387715566996710177045629889126562500 * 1610488137962877894513309203129041 := rfl
  have hBridge21 : ((q11EdgeS001G034082P03U ^ 2) + (q11EdgeS001G034082Y ^ 2)) = N3.frac (7953786700483390428309021322679247466401) (2516387715566996710177045629889126562500) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G034082P03LogArgument = N3.frac (7953786700483390428309021322679247466401) (2516387715566996710177045629889126562500) := rfl
  have hInt23 : (2516387715566996710177045629889126562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2516387715566996710177045629889126562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (7953786700483390428309021322679247466401 : Int) * 2516387715566996710177045629889126562500 = (7953786700483390428309021322679247466401 : Int) * 2516387715566996710177045629889126562500 := rfl
  have hBridge26 : ((q11EdgeS001G034082P03U ^ 2) + (q11EdgeS001G034082Y ^ 2)) = q11EdgeS001G034082P03LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G034082P03AtanArgument_exact : q11EdgeS001G034082P03U / q11EdgeS001G034082Y = q11EdgeS001G034082P03AtanArgument := by
  have hBridge1 : q11EdgeS001G034082P03U = N3.frac (88943169934928331951) (50163609475066651250) := rfl
  have hBridge2 : q11EdgeS001G034082Y = N3.frac (5239799838000000) (40130887580053321) := rfl
  have hInt3 : (50163609475066651250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (40130887580053321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2183249932500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5239799838000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (88943169934928331951 : Int) * 40130887580053321 * (2183249932500000000 : Int) = (29647723311642777317 : Int) * 50163609475066651250 * (5239799838000000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G034082P03U / q11EdgeS001G034082Y) = N3.frac (29647723311642777317) (2183249932500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G034082P03AtanArgument = N3.frac (29647723311642777317) (2183249932500000000) := rfl
  have hInt10 : (2183249932500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (2183249932500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (29647723311642777317 : Int) * 2183249932500000000 = (29647723311642777317 : Int) * 2183249932500000000 := rfl
  have hBridge13 : (q11EdgeS001G034082P03U / q11EdgeS001G034082Y) = q11EdgeS001G034082P03AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G034082P03LogK : Int := 2
def q11EdgeS001G034082P03LogDown : Rat := ((868832822137 : Rat) / 1099511627776)
def q11EdgeS001G034082P03LogUp : Rat := ((434416411069 : Rat) / 549755813888)
def q11EdgeS001G034082P03LogY : Rat := ((-230678805639 : Rat) / 1968344449913)
theorem q11EdgeS001G034082P03LogK_exact : logRed q11EdgeS001G034082P03LogArgument = q11EdgeS001G034082P03LogK := by
  have hBridge1 : q11EdgeS001G034082P03LogArgument = N3.frac (7953786700483390428309021322679247466401) (2516387715566996710177045629889126562500) := rfl
  have hInt2 : (2516387715566996710177045629889126562500 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-959162961314497253420393247776812506399 : Int) * 7953786700483390428309021322679247466401 + (3031717870066194830241859231507550391904 : Int) * 2516387715566996710177045629889126562500 = 1 := rfl
  have hBridge4 : q11EdgeS001G034082P03LogArgument.num = (7953786700483390428309021322679247466401 : Int) ∧ q11EdgeS001G034082P03LogArgument.den = (2516387715566996710177045629889126562500 : Nat) := N3.canonical hInt2 (-959162961314497253420393247776812506399) (3031717870066194830241859231507550391904) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 132 ≤ 7953786700483390428309021322679247466401 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (7953786700483390428309021322679247466401 : Nat) < 2 ^ (132 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 7953786700483390428309021322679247466401 = 132 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 130 ≤ 2516387715566996710177045629889126562500 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (2516387715566996710177045629889126562500 : Nat) < 2 ^ (130 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 2516387715566996710177045629889126562500 = 130 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (2516387715566996710177045629889126562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (10065550862267986840708182519556506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (7953786700483390428309021322679247466401 : Int) * 1 * (10065550862267986840708182519556506250000 : Int) = (7953786700483390428309021322679247466401 : Int) * 2516387715566996710177045629889126562500 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS001G034082P03LogArgument / pow2z (2 : Int)) = N3.frac (7953786700483390428309021322679247466401) (10065550862267986840708182519556506250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (10065550862267986840708182519556506250000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10065550862267986840708182519556506249999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (7953786700483390428309021322679247466401 : Int) * 3 ≤ (4 : Int) * 10065550862267986840708182519556506250000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 16400843347621776077905666110188282600797 rfl
  have hBridge42 : (q11EdgeS001G034082P03LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (10065550862267986840708182519556506250000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10065550862267986840708182519556506249999 rfl
  have hInt45 : (2 : Int) * 10065550862267986840708182519556506250000 ≤ (7953786700483390428309021322679247466401 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3730258376914197603510698928924729899203 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS001G034082P03LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (132 : Int) - 130 = 2 := rfl
  have he : (Nat.log2 q11EdgeS001G034082P03LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G034082P03LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 7953786700483390428309021322679247466401 : Int) - (Nat.log2 2516387715566996710177045629889126562500 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS001G034082P03LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS001G034082P03LogDown_exact : rdn (q11EdgeS001G034082P03LogArgument / pow2z q11EdgeS001G034082P03LogK) = q11EdgeS001G034082P03LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G034082P03LogK = pow2z (2 : Int) := by simp only [q11EdgeS001G034082P03LogK]
  have hBridge8 : pow2z q11EdgeS001G034082P03LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G034082P03LogArgument = N3.frac (7953786700483390428309021322679247466401) (2516387715566996710177045629889126562500) := rfl
  have hInt10 : (2516387715566996710177045629889126562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (10065550862267986840708182519556506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7953786700483390428309021322679247466401 : Int) * 1 * (10065550862267986840708182519556506250000 : Int) = (7953786700483390428309021322679247466401 : Int) * 2516387715566996710177045629889126562500 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS001G034082P03LogArgument / pow2z q11EdgeS001G034082P03LogK) = N3.frac (7953786700483390428309021322679247466401) (10065550862267986840708182519556506250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (10065550862267986840708182519556506250000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (868832822137 : Int) * 10065550862267986840708182519556506250000 ≤ (7953786700483390428309021322679247466401 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3783980679320971510181408489908522104176 rfl
  have hInt18 : (7953786700483390428309021322679247466401 : Int) * 1099511627776 < ((868832822137 : Int)+1) * 10065550862267986840708182519556506250000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6281570182947015330526774029647984145823 rfl
  have hBridge19 : (rdn (q11EdgeS001G034082P03LogArgument / pow2z q11EdgeS001G034082P03LogK)) = N3.frac (868832822137) 1099511627776 := root129_rdn_cert (868832822137 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G034082P03LogDown = N3.frac (868832822137) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (868832822137 : Int) * 1099511627776 = (868832822137 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS001G034082P03LogArgument / pow2z q11EdgeS001G034082P03LogK)) = q11EdgeS001G034082P03LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G034082P03LogUp_exact : rup (q11EdgeS001G034082P03LogArgument / pow2z q11EdgeS001G034082P03LogK) = q11EdgeS001G034082P03LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G034082P03LogK = pow2z (2 : Int) := by simp only [q11EdgeS001G034082P03LogK]
  have hBridge8 : pow2z q11EdgeS001G034082P03LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G034082P03LogArgument = N3.frac (7953786700483390428309021322679247466401) (2516387715566996710177045629889126562500) := rfl
  have hInt10 : (2516387715566996710177045629889126562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (10065550862267986840708182519556506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7953786700483390428309021322679247466401 : Int) * 1 * (10065550862267986840708182519556506250000 : Int) = (7953786700483390428309021322679247466401 : Int) * 2516387715566996710177045629889126562500 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS001G034082P03LogArgument / pow2z q11EdgeS001G034082P03LogK) = N3.frac (7953786700483390428309021322679247466401) (10065550862267986840708182519556506250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (10065550862267986840708182519556506250000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((868832822138 : Int)-1) * 10065550862267986840708182519556506250000 < (7953786700483390428309021322679247466401 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3783980679320971510181408489908522104175 rfl
  have hInt18 : (7953786700483390428309021322679247466401 : Int) * 1099511627776 ≤ (868832822138 : Int) * 10065550862267986840708182519556506250000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6281570182947015330526774029647984145824 rfl
  have hBridge19 : (rup (q11EdgeS001G034082P03LogArgument / pow2z q11EdgeS001G034082P03LogK)) = N3.frac (868832822138) 1099511627776 := root129_rup_cert (868832822138 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G034082P03LogUp = N3.frac (434416411069) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (868832822138 : Int) * 549755813888 = (434416411069 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS001G034082P03LogArgument / pow2z q11EdgeS001G034082P03LogK)) = q11EdgeS001G034082P03LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G034082P03LogY_exact : logCoordinate q11EdgeS001G034082P03LogDown = q11EdgeS001G034082P03LogY := by
  have hBridge1 : q11EdgeS001G034082P03LogDown = N3.frac (868832822137) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((868832822137 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-230678805639 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS001G034082P03LogDown - (1 : Rat)) = N3.frac (-230678805639) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((868832822137 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1968344449913 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS001G034082P03LogDown + (1 : Rat)) = N3.frac (1968344449913) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1968344449913 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1968344449913 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-230678805639 : Int) * 1099511627776 * (1968344449913 : Int) = (-230678805639 : Int) * 1099511627776 * (1968344449913 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G034082P03LogDown - (1 : Rat)) / (q11EdgeS001G034082P03LogDown + (1 : Rat))) = N3.frac (-230678805639) (1968344449913) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G034082P03LogDown = ((q11EdgeS001G034082P03LogDown - (1 : Rat)) / (q11EdgeS001G034082P03LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G034082P03LogDown = N3.frac (-230678805639) (1968344449913) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G034082P03LogY = N3.frac (-230678805639) (1968344449913) := rfl
  have hInt23 : (1968344449913 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1968344449913 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-230678805639 : Int) * 1968344449913 = (-230678805639 : Int) * 1968344449913 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G034082P03LogDown = q11EdgeS001G034082P03LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G034082P03LogH0 : Rat := ((337654030018623971812171155366241231813373790522535896266571868371295705585948244671507417988338740974408291033991703195011148 : Rat) / 336102489618431216129587328054532333718128719547908202997544403864251966875323345766163990236167965979087510673906868446506865)
def q11EdgeS001G034082P03LogH1 : Rat := ((87471979544944703907688486030223416195222513615042904221886017749261870033479646230028035568315324769 : Rat) / 260250027559521926050530198147907077691282826884050791362316453931250935985747819457311410162135874755)
def q11EdgeS001G034082P03LogH2 : Rat := ((4522543203404430128717777072833331137581327415139487581874395319627884943968 : Rat) / 22390682385015022935963319923387390335210714249699109825071739438102430888465)
def q11EdgeS001G034082P03LogH3 : Rat := ((166902701468419352641776557037263776251848796093655 : Rat) / 1155833094123979716101935755420816729151189039511597)
def q11EdgeS001G034082P03LogH4 : Rat := ((43097093010875736066568148 : Rat) / 383563607476827746005049331)
def q11EdgeS001G034082P03LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G034082P03LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G034082P03LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G034082P03LogP1 : Rat := ((53212711371035538198321 : Rat) / 3874379873503310565707569)
def q11EdgeS001G034082P03LogP2 : Rat := ((2831592651457134867420802722579721902727219041 : Rat) / 15010819404207528780544620200270347131833623889761)
def q11EdgeS001G034082P03LogP3 : Rat := ((150676722482333749979895296366314570676186499475940562592043865430161 : Rat) / 58157616584454605028476155645162052818729127921296389156030492047019301009)
def q11EdgeS001G034082P03LogP4 : Rat := ((8017916943786047263418180914566899485188773657456630202852148570387726419767119497592959681 : Rat) / 225324699185733269307818353374811322676435347951559126720620306433983494359954822040962259880637121)
def q11EdgeS001G034082P03LogP5 : Rat := ((426655100126622307327705642636949266417417637715414396375014037107857681651714314510850667934033597134276734895601 : Rat) / 872993479528392769167759293648135931735399271553008319474141308738316797078761937054971403210825885659967560191965892068849)
def q11EdgeS001G034082P03LogP6 : Rat := ((22703474698018220946522224689057727268506170619347347765139624358870988162217774264972995546615015851266615626160334774450587209568485921 : Rat) / 3382308366784429318942755989327199451041039381969700016520184802431334731092700800653638197022445985157310288467293200226466344071547523374948418081)
theorem q11EdgeS001G034082P03LogH6_exact : hsum (q11EdgeS001G034082P03LogY ^ 2) 6 0 = q11EdgeS001G034082P03LogH6 := by
  have hBridge1 : q11EdgeS001G034082P03LogY = N3.frac (-230678805639) (1968344449913) := rfl
  have hInt2 : (1968344449913 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1968344449913 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3874379873503310565707569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-230678805639 : Int) * (-230678805639 : Int) * (3874379873503310565707569 : Int) = (53212711371035538198321 : Int) * 1968344449913 * 1968344449913 := rfl
  have hBridge6 : (q11EdgeS001G034082P03LogY * q11EdgeS001G034082P03LogY) = N3.frac (53212711371035538198321) (3874379873503310565707569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G034082P03LogY ^ 2) = (q11EdgeS001G034082P03LogY * q11EdgeS001G034082P03LogY) := pow_two q11EdgeS001G034082P03LogY
  have hBridge8 : (q11EdgeS001G034082P03LogY ^ 2) = N3.frac (53212711371035538198321) (3874379873503310565707569) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G034082P03LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G034082P03LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G034082P03LogH5_exact : hsum (q11EdgeS001G034082P03LogY ^ 2) 5 1 = q11EdgeS001G034082P03LogH5 := by
  have hBridge1 : q11EdgeS001G034082P03LogY = N3.frac (-230678805639) (1968344449913) := rfl
  have hInt2 : (1968344449913 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1968344449913 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3874379873503310565707569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-230678805639 : Int) * (-230678805639 : Int) * (3874379873503310565707569 : Int) = (53212711371035538198321 : Int) * 1968344449913 * 1968344449913 := rfl
  have hBridge6 : (q11EdgeS001G034082P03LogY * q11EdgeS001G034082P03LogY) = N3.frac (53212711371035538198321) (3874379873503310565707569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G034082P03LogY ^ 2) = (q11EdgeS001G034082P03LogY * q11EdgeS001G034082P03LogY) := pow_two q11EdgeS001G034082P03LogY
  have hBridge8 : (q11EdgeS001G034082P03LogY ^ 2) = N3.frac (53212711371035538198321) (3874379873503310565707569) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G034082P03LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G034082P03LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3874379873503310565707569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (53212711371035538198321 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3874379873503310565707569 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G034082P03LogY ^ 2) * q11EdgeS001G034082P03LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G034082P03LogY ^ 2) * q11EdgeS001G034082P03LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G034082P03LogY ^ 2) * q11EdgeS001G034082P03LogH6)) = q11EdgeS001G034082P03LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G034082P03LogY ^ 2) 5 0 q11EdgeS001G034082P03LogH6 q11EdgeS001G034082P03LogH5 q11EdgeS001G034082P03LogH6_exact hBridge32
theorem q11EdgeS001G034082P03LogH4_exact : hsum (q11EdgeS001G034082P03LogY ^ 2) 4 2 = q11EdgeS001G034082P03LogH4 := by
  have hBridge1 : q11EdgeS001G034082P03LogY = N3.frac (-230678805639) (1968344449913) := rfl
  have hInt2 : (1968344449913 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1968344449913 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3874379873503310565707569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-230678805639 : Int) * (-230678805639 : Int) * (3874379873503310565707569 : Int) = (53212711371035538198321 : Int) * 1968344449913 * 1968344449913 := rfl
  have hBridge6 : (q11EdgeS001G034082P03LogY * q11EdgeS001G034082P03LogY) = N3.frac (53212711371035538198321) (3874379873503310565707569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G034082P03LogY ^ 2) = (q11EdgeS001G034082P03LogY * q11EdgeS001G034082P03LogY) := pow_two q11EdgeS001G034082P03LogY
  have hBridge8 : (q11EdgeS001G034082P03LogY ^ 2) = N3.frac (53212711371035538198321) (3874379873503310565707569) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G034082P03LogH4 = N3.frac (43097093010875736066568148) (383563607476827746005049331) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G034082P03LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3874379873503310565707569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (42618178608536416222783259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (53212711371035538198321 : Int) * (1 : Int) * (42618178608536416222783259 : Int) = (53212711371035538198321 : Int) * 3874379873503310565707569 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G034082P03LogY ^ 2) * q11EdgeS001G034082P03LogH5) = N3.frac (53212711371035538198321) (42618178608536416222783259) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (42618178608536416222783259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (383563607476827746005049331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 42618178608536416222783259 + (53212711371035538198321 : Int) * 9) * (383563607476827746005049331 : Int) = (43097093010875736066568148 : Int) * 9 * 42618178608536416222783259 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G034082P03LogY ^ 2) * q11EdgeS001G034082P03LogH5)) = N3.frac (43097093010875736066568148) (383563607476827746005049331) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (383563607476827746005049331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (383563607476827746005049331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (43097093010875736066568148 : Int) * 383563607476827746005049331 = (43097093010875736066568148 : Int) * 383563607476827746005049331 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G034082P03LogY ^ 2) * q11EdgeS001G034082P03LogH5)) = q11EdgeS001G034082P03LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G034082P03LogY ^ 2) 4 1 q11EdgeS001G034082P03LogH5 q11EdgeS001G034082P03LogH4 q11EdgeS001G034082P03LogH5_exact hBridge32
theorem q11EdgeS001G034082P03LogH3_exact : hsum (q11EdgeS001G034082P03LogY ^ 2) 3 3 = q11EdgeS001G034082P03LogH3 := by
  have hBridge1 : q11EdgeS001G034082P03LogY = N3.frac (-230678805639) (1968344449913) := rfl
  have hInt2 : (1968344449913 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1968344449913 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3874379873503310565707569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-230678805639 : Int) * (-230678805639 : Int) * (3874379873503310565707569 : Int) = (53212711371035538198321 : Int) * 1968344449913 * 1968344449913 := rfl
  have hBridge6 : (q11EdgeS001G034082P03LogY * q11EdgeS001G034082P03LogY) = N3.frac (53212711371035538198321) (3874379873503310565707569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G034082P03LogY ^ 2) = (q11EdgeS001G034082P03LogY * q11EdgeS001G034082P03LogY) := pow_two q11EdgeS001G034082P03LogY
  have hBridge8 : (q11EdgeS001G034082P03LogY ^ 2) = N3.frac (53212711371035538198321) (3874379873503310565707569) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G034082P03LogH3 = N3.frac (166902701468419352641776557037263776251848796093655) (1155833094123979716101935755420816729151189039511597) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G034082P03LogH4 = N3.frac (43097093010875736066568148) (383563607476827746005049331) := rfl
  have hInt19 : (3874379873503310565707569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (383563607476827746005049331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (165119013446282816585990822202973818450169862787371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (53212711371035538198321 : Int) * (43097093010875736066568148 : Int) * (165119013446282816585990822202973818450169862787371 : Int) = (254812574590933722255104976327136828811276186612 : Int) * 3874379873503310565707569 * 383563607476827746005049331 := rfl
  have hBridge23 : ((q11EdgeS001G034082P03LogY ^ 2) * q11EdgeS001G034082P03LogH4) = N3.frac (254812574590933722255104976327136828811276186612) (165119013446282816585990822202973818450169862787371) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (165119013446282816585990822202973818450169862787371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1155833094123979716101935755420816729151189039511597 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 165119013446282816585990822202973818450169862787371 + (254812574590933722255104976327136828811276186612 : Int) * 7) * (1155833094123979716101935755420816729151189039511597 : Int) = (166902701468419352641776557037263776251848796093655 : Int) * 7 * 165119013446282816585990822202973818450169862787371 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G034082P03LogY ^ 2) * q11EdgeS001G034082P03LogH4)) = N3.frac (166902701468419352641776557037263776251848796093655) (1155833094123979716101935755420816729151189039511597) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1155833094123979716101935755420816729151189039511597 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1155833094123979716101935755420816729151189039511597 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (166902701468419352641776557037263776251848796093655 : Int) * 1155833094123979716101935755420816729151189039511597 = (166902701468419352641776557037263776251848796093655 : Int) * 1155833094123979716101935755420816729151189039511597 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G034082P03LogY ^ 2) * q11EdgeS001G034082P03LogH4)) = q11EdgeS001G034082P03LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G034082P03LogY ^ 2) 3 2 q11EdgeS001G034082P03LogH4 q11EdgeS001G034082P03LogH3 q11EdgeS001G034082P03LogH4_exact hBridge32
theorem q11EdgeS001G034082P03LogH2_exact : hsum (q11EdgeS001G034082P03LogY ^ 2) 2 4 = q11EdgeS001G034082P03LogH2 := by
  have hBridge1 : q11EdgeS001G034082P03LogY = N3.frac (-230678805639) (1968344449913) := rfl
  have hInt2 : (1968344449913 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1968344449913 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3874379873503310565707569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-230678805639 : Int) * (-230678805639 : Int) * (3874379873503310565707569 : Int) = (53212711371035538198321 : Int) * 1968344449913 * 1968344449913 := rfl
  have hBridge6 : (q11EdgeS001G034082P03LogY * q11EdgeS001G034082P03LogY) = N3.frac (53212711371035538198321) (3874379873503310565707569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G034082P03LogY ^ 2) = (q11EdgeS001G034082P03LogY * q11EdgeS001G034082P03LogY) := pow_two q11EdgeS001G034082P03LogY
  have hBridge8 : (q11EdgeS001G034082P03LogY ^ 2) = N3.frac (53212711371035538198321) (3874379873503310565707569) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G034082P03LogH2 = N3.frac (4522543203404430128717777072833331137581327415139487581874395319627884943968) (22390682385015022935963319923387390335210714249699109825071739438102430888465) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G034082P03LogH3 = N3.frac (166902701468419352641776557037263776251848796093655) (1155833094123979716101935755420816729151189039511597) := rfl
  have hInt19 : (3874379873503310565707569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1155833094123979716101935755420816729151189039511597 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4478136477003004587192663984677478067042142849939821965014347887620486177693 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (53212711371035538198321 : Int) * (166902701468419352641776557037263776251848796093655 : Int) * (4478136477003004587192663984677478067042142849939821965014347887620486177693 : Int) = (8881345280285108305022617631170614107836913039933123372009486401479753255 : Int) * 3874379873503310565707569 * 1155833094123979716101935755420816729151189039511597 := rfl
  have hBridge23 : ((q11EdgeS001G034082P03LogY ^ 2) * q11EdgeS001G034082P03LogH3) = N3.frac (8881345280285108305022617631170614107836913039933123372009486401479753255) (4478136477003004587192663984677478067042142849939821965014347887620486177693) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4478136477003004587192663984677478067042142849939821965014347887620486177693 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (22390682385015022935963319923387390335210714249699109825071739438102430888465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 4478136477003004587192663984677478067042142849939821965014347887620486177693 + (8881345280285108305022617631170614107836913039933123372009486401479753255 : Int) * 5) * (22390682385015022935963319923387390335210714249699109825071739438102430888465 : Int) = (4522543203404430128717777072833331137581327415139487581874395319627884943968 : Int) * 5 * 4478136477003004587192663984677478067042142849939821965014347887620486177693 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G034082P03LogY ^ 2) * q11EdgeS001G034082P03LogH3)) = N3.frac (4522543203404430128717777072833331137581327415139487581874395319627884943968) (22390682385015022935963319923387390335210714249699109825071739438102430888465) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (22390682385015022935963319923387390335210714249699109825071739438102430888465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (22390682385015022935963319923387390335210714249699109825071739438102430888465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (4522543203404430128717777072833331137581327415139487581874395319627884943968 : Int) * 22390682385015022935963319923387390335210714249699109825071739438102430888465 = (4522543203404430128717777072833331137581327415139487581874395319627884943968 : Int) * 22390682385015022935963319923387390335210714249699109825071739438102430888465 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G034082P03LogY ^ 2) * q11EdgeS001G034082P03LogH3)) = q11EdgeS001G034082P03LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G034082P03LogY ^ 2) 2 3 q11EdgeS001G034082P03LogH3 q11EdgeS001G034082P03LogH2 q11EdgeS001G034082P03LogH3_exact hBridge32
theorem q11EdgeS001G034082P03LogH1_exact : hsum (q11EdgeS001G034082P03LogY ^ 2) 1 5 = q11EdgeS001G034082P03LogH1 := by
  have hBridge1 : q11EdgeS001G034082P03LogY = N3.frac (-230678805639) (1968344449913) := rfl
  have hInt2 : (1968344449913 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1968344449913 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3874379873503310565707569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-230678805639 : Int) * (-230678805639 : Int) * (3874379873503310565707569 : Int) = (53212711371035538198321 : Int) * 1968344449913 * 1968344449913 := rfl
  have hBridge6 : (q11EdgeS001G034082P03LogY * q11EdgeS001G034082P03LogY) = N3.frac (53212711371035538198321) (3874379873503310565707569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G034082P03LogY ^ 2) = (q11EdgeS001G034082P03LogY * q11EdgeS001G034082P03LogY) := pow_two q11EdgeS001G034082P03LogY
  have hBridge8 : (q11EdgeS001G034082P03LogY ^ 2) = N3.frac (53212711371035538198321) (3874379873503310565707569) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G034082P03LogH1 = N3.frac (87471979544944703907688486030223416195222513615042904221886017749261870033479646230028035568315324769) (260250027559521926050530198147907077691282826884050791362316453931250935985747819457311410162135874755) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G034082P03LogH2 = N3.frac (4522543203404430128717777072833331137581327415139487581874395319627884943968) (22390682385015022935963319923387390335210714249699109825071739438102430888465) := rfl
  have hInt19 : (3874379873503310565707569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (22390682385015022935963319923387390335210714249699109825071739438102430888465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (86750009186507308683510066049302359230427608961350263787438817977083645328582606485770470054045291585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (53212711371035538198321 : Int) * (4522543203404430128717777072833331137581327415139487581874395319627884943968 : Int) * (86750009186507308683510066049302359230427608961350263787438817977083645328582606485770470054045291585 : Int) = (240656786145798408059473326973685654931634884564213478149066590726074901632346581419188504756677728 : Int) * 3874379873503310565707569 * 22390682385015022935963319923387390335210714249699109825071739438102430888465 := rfl
  have hBridge23 : ((q11EdgeS001G034082P03LogY ^ 2) * q11EdgeS001G034082P03LogH2) = N3.frac (240656786145798408059473326973685654931634884564213478149066590726074901632346581419188504756677728) (86750009186507308683510066049302359230427608961350263787438817977083645328582606485770470054045291585) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (86750009186507308683510066049302359230427608961350263787438817977083645328582606485770470054045291585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (260250027559521926050530198147907077691282826884050791362316453931250935985747819457311410162135874755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 86750009186507308683510066049302359230427608961350263787438817977083645328582606485770470054045291585 + (240656786145798408059473326973685654931634884564213478149066590726074901632346581419188504756677728 : Int) * 3) * (260250027559521926050530198147907077691282826884050791362316453931250935985747819457311410162135874755 : Int) = (87471979544944703907688486030223416195222513615042904221886017749261870033479646230028035568315324769 : Int) * 3 * 86750009186507308683510066049302359230427608961350263787438817977083645328582606485770470054045291585 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G034082P03LogY ^ 2) * q11EdgeS001G034082P03LogH2)) = N3.frac (87471979544944703907688486030223416195222513615042904221886017749261870033479646230028035568315324769) (260250027559521926050530198147907077691282826884050791362316453931250935985747819457311410162135874755) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (260250027559521926050530198147907077691282826884050791362316453931250935985747819457311410162135874755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (260250027559521926050530198147907077691282826884050791362316453931250935985747819457311410162135874755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (87471979544944703907688486030223416195222513615042904221886017749261870033479646230028035568315324769 : Int) * 260250027559521926050530198147907077691282826884050791362316453931250935985747819457311410162135874755 = (87471979544944703907688486030223416195222513615042904221886017749261870033479646230028035568315324769 : Int) * 260250027559521926050530198147907077691282826884050791362316453931250935985747819457311410162135874755 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G034082P03LogY ^ 2) * q11EdgeS001G034082P03LogH2)) = q11EdgeS001G034082P03LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G034082P03LogY ^ 2) 1 4 q11EdgeS001G034082P03LogH2 q11EdgeS001G034082P03LogH1 q11EdgeS001G034082P03LogH2_exact hBridge32
theorem q11EdgeS001G034082P03LogH0_exact : hsum (q11EdgeS001G034082P03LogY ^ 2) 0 6 = q11EdgeS001G034082P03LogH0 := by
  have hBridge1 : q11EdgeS001G034082P03LogY = N3.frac (-230678805639) (1968344449913) := rfl
  have hInt2 : (1968344449913 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1968344449913 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3874379873503310565707569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-230678805639 : Int) * (-230678805639 : Int) * (3874379873503310565707569 : Int) = (53212711371035538198321 : Int) * 1968344449913 * 1968344449913 := rfl
  have hBridge6 : (q11EdgeS001G034082P03LogY * q11EdgeS001G034082P03LogY) = N3.frac (53212711371035538198321) (3874379873503310565707569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G034082P03LogY ^ 2) = (q11EdgeS001G034082P03LogY * q11EdgeS001G034082P03LogY) := pow_two q11EdgeS001G034082P03LogY
  have hBridge8 : (q11EdgeS001G034082P03LogY ^ 2) = N3.frac (53212711371035538198321) (3874379873503310565707569) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G034082P03LogH0 = N3.frac (337654030018623971812171155366241231813373790522535896266571868371295705585948244671507417988338740974408291033991703195011148) (336102489618431216129587328054532333718128719547908202997544403864251966875323345766163990236167965979087510673906868446506865) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G034082P03LogH1 = N3.frac (87471979544944703907688486030223416195222513615042904221886017749261870033479646230028035568315324769) (260250027559521926050530198147907077691282826884050791362316453931250935985747819457311410162135874755) := rfl
  have hInt19 : (3874379873503310565707569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (260250027559521926050530198147907077691282826884050791362316453931250935985747819457311410162135874755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (336102489618431216129587328054532333718128719547908202997544403864251966875323345766163990236167965979087510673906868446506865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (53212711371035538198321 : Int) * (87471979544944703907688486030223416195222513615042904221886017749261870033479646230028035568315324769 : Int) * (336102489618431216129587328054532333718128719547908202997544403864251966875323345766163990236167965979087510673906868446506865 : Int) = (1551540400192755682583827311708898095245070974627693269027464507043738710624898905343427752170774995320780360084834748504283 : Int) * 3874379873503310565707569 * 260250027559521926050530198147907077691282826884050791362316453931250935985747819457311410162135874755 := rfl
  have hBridge23 : ((q11EdgeS001G034082P03LogY ^ 2) * q11EdgeS001G034082P03LogH1) = N3.frac (1551540400192755682583827311708898095245070974627693269027464507043738710624898905343427752170774995320780360084834748504283) (336102489618431216129587328054532333718128719547908202997544403864251966875323345766163990236167965979087510673906868446506865) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (336102489618431216129587328054532333718128719547908202997544403864251966875323345766163990236167965979087510673906868446506865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (336102489618431216129587328054532333718128719547908202997544403864251966875323345766163990236167965979087510673906868446506865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 336102489618431216129587328054532333718128719547908202997544403864251966875323345766163990236167965979087510673906868446506865 + (1551540400192755682583827311708898095245070974627693269027464507043738710624898905343427752170774995320780360084834748504283 : Int) * 1) * (336102489618431216129587328054532333718128719547908202997544403864251966875323345766163990236167965979087510673906868446506865 : Int) = (337654030018623971812171155366241231813373790522535896266571868371295705585948244671507417988338740974408291033991703195011148 : Int) * 1 * 336102489618431216129587328054532333718128719547908202997544403864251966875323345766163990236167965979087510673906868446506865 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G034082P03LogY ^ 2) * q11EdgeS001G034082P03LogH1)) = N3.frac (337654030018623971812171155366241231813373790522535896266571868371295705585948244671507417988338740974408291033991703195011148) (336102489618431216129587328054532333718128719547908202997544403864251966875323345766163990236167965979087510673906868446506865) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (336102489618431216129587328054532333718128719547908202997544403864251966875323345766163990236167965979087510673906868446506865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (336102489618431216129587328054532333718128719547908202997544403864251966875323345766163990236167965979087510673906868446506865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (337654030018623971812171155366241231813373790522535896266571868371295705585948244671507417988338740974408291033991703195011148 : Int) * 336102489618431216129587328054532333718128719547908202997544403864251966875323345766163990236167965979087510673906868446506865 = (337654030018623971812171155366241231813373790522535896266571868371295705585948244671507417988338740974408291033991703195011148 : Int) * 336102489618431216129587328054532333718128719547908202997544403864251966875323345766163990236167965979087510673906868446506865 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G034082P03LogY ^ 2) * q11EdgeS001G034082P03LogH1)) = q11EdgeS001G034082P03LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G034082P03LogY ^ 2) 0 5 q11EdgeS001G034082P03LogH1 q11EdgeS001G034082P03LogH0 q11EdgeS001G034082P03LogH1_exact hBridge32
theorem q11EdgeS001G034082P03LogP0_exact : (q11EdgeS001G034082P03LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G034082P03LogP0 := by
  have hBridge1 : q11EdgeS001G034082P03LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G034082P03LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G034082P03LogP1_exact : (q11EdgeS001G034082P03LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G034082P03LogP1 := by
  have hBridge1 : q11EdgeS001G034082P03LogP1 = N3.frac (53212711371035538198321) (3874379873503310565707569) := rfl
  have hBridge2 : q11EdgeS001G034082P03LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G034082P03LogY = N3.frac (-230678805639) (1968344449913) := rfl
  have hInt4 : (1968344449913 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1968344449913 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3874379873503310565707569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-230678805639 : Int) * (-230678805639 : Int) * (3874379873503310565707569 : Int) = (53212711371035538198321 : Int) * 1968344449913 * 1968344449913 := rfl
  have hBridge8 : (q11EdgeS001G034082P03LogY * q11EdgeS001G034082P03LogY) = N3.frac (53212711371035538198321) (3874379873503310565707569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G034082P03LogY ^ 2) = (q11EdgeS001G034082P03LogY * q11EdgeS001G034082P03LogY) := pow_two q11EdgeS001G034082P03LogY
  have hBridge10 : (q11EdgeS001G034082P03LogY ^ 2) = N3.frac (53212711371035538198321) (3874379873503310565707569) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3874379873503310565707569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3874379873503310565707569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (53212711371035538198321 : Int) * (3874379873503310565707569 : Int) = (53212711371035538198321 : Int) * 1 * 3874379873503310565707569 := rfl
  have hBridge15 : (q11EdgeS001G034082P03LogP0 * (q11EdgeS001G034082P03LogY ^ 2)) = N3.frac (53212711371035538198321) (3874379873503310565707569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3874379873503310565707569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3874379873503310565707569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (53212711371035538198321 : Int) * 3874379873503310565707569 = (53212711371035538198321 : Int) * 3874379873503310565707569 := rfl
  have hBridge19 : (q11EdgeS001G034082P03LogP0 * (q11EdgeS001G034082P03LogY ^ 2)) = q11EdgeS001G034082P03LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G034082P03LogY ^ 2) 0 q11EdgeS001G034082P03LogP0 q11EdgeS001G034082P03LogP1 q11EdgeS001G034082P03LogP0_exact hBridge19
theorem q11EdgeS001G034082P03LogP2_exact : (q11EdgeS001G034082P03LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G034082P03LogP2 := by
  have hBridge1 : q11EdgeS001G034082P03LogP2 = N3.frac (2831592651457134867420802722579721902727219041) (15010819404207528780544620200270347131833623889761) := rfl
  have hBridge2 : q11EdgeS001G034082P03LogP1 = N3.frac (53212711371035538198321) (3874379873503310565707569) := rfl
  have hBridge3 : q11EdgeS001G034082P03LogY = N3.frac (-230678805639) (1968344449913) := rfl
  have hInt4 : (1968344449913 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1968344449913 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3874379873503310565707569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-230678805639 : Int) * (-230678805639 : Int) * (3874379873503310565707569 : Int) = (53212711371035538198321 : Int) * 1968344449913 * 1968344449913 := rfl
  have hBridge8 : (q11EdgeS001G034082P03LogY * q11EdgeS001G034082P03LogY) = N3.frac (53212711371035538198321) (3874379873503310565707569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G034082P03LogY ^ 2) = (q11EdgeS001G034082P03LogY * q11EdgeS001G034082P03LogY) := pow_two q11EdgeS001G034082P03LogY
  have hBridge10 : (q11EdgeS001G034082P03LogY ^ 2) = N3.frac (53212711371035538198321) (3874379873503310565707569) := hBridge9.trans hBridge8
  have hInt11 : (3874379873503310565707569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3874379873503310565707569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (15010819404207528780544620200270347131833623889761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (53212711371035538198321 : Int) * (53212711371035538198321 : Int) * (15010819404207528780544620200270347131833623889761 : Int) = (2831592651457134867420802722579721902727219041 : Int) * 3874379873503310565707569 * 3874379873503310565707569 := rfl
  have hBridge15 : (q11EdgeS001G034082P03LogP1 * (q11EdgeS001G034082P03LogY ^ 2)) = N3.frac (2831592651457134867420802722579721902727219041) (15010819404207528780544620200270347131833623889761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (15010819404207528780544620200270347131833623889761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (15010819404207528780544620200270347131833623889761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2831592651457134867420802722579721902727219041 : Int) * 15010819404207528780544620200270347131833623889761 = (2831592651457134867420802722579721902727219041 : Int) * 15010819404207528780544620200270347131833623889761 := rfl
  have hBridge19 : (q11EdgeS001G034082P03LogP1 * (q11EdgeS001G034082P03LogY ^ 2)) = q11EdgeS001G034082P03LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G034082P03LogY ^ 2) 1 q11EdgeS001G034082P03LogP1 q11EdgeS001G034082P03LogP2 q11EdgeS001G034082P03LogP1_exact hBridge19
theorem q11EdgeS001G034082P03LogP3_exact : (q11EdgeS001G034082P03LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G034082P03LogP3 := by
  have hBridge1 : q11EdgeS001G034082P03LogP3 = N3.frac (150676722482333749979895296366314570676186499475940562592043865430161) (58157616584454605028476155645162052818729127921296389156030492047019301009) := rfl
  have hBridge2 : q11EdgeS001G034082P03LogP2 = N3.frac (2831592651457134867420802722579721902727219041) (15010819404207528780544620200270347131833623889761) := rfl
  have hBridge3 : q11EdgeS001G034082P03LogY = N3.frac (-230678805639) (1968344449913) := rfl
  have hInt4 : (1968344449913 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1968344449913 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3874379873503310565707569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-230678805639 : Int) * (-230678805639 : Int) * (3874379873503310565707569 : Int) = (53212711371035538198321 : Int) * 1968344449913 * 1968344449913 := rfl
  have hBridge8 : (q11EdgeS001G034082P03LogY * q11EdgeS001G034082P03LogY) = N3.frac (53212711371035538198321) (3874379873503310565707569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G034082P03LogY ^ 2) = (q11EdgeS001G034082P03LogY * q11EdgeS001G034082P03LogY) := pow_two q11EdgeS001G034082P03LogY
  have hBridge10 : (q11EdgeS001G034082P03LogY ^ 2) = N3.frac (53212711371035538198321) (3874379873503310565707569) := hBridge9.trans hBridge8
  have hInt11 : (15010819404207528780544620200270347131833623889761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3874379873503310565707569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (58157616584454605028476155645162052818729127921296389156030492047019301009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2831592651457134867420802722579721902727219041 : Int) * (53212711371035538198321 : Int) * (58157616584454605028476155645162052818729127921296389156030492047019301009 : Int) = (150676722482333749979895296366314570676186499475940562592043865430161 : Int) * 15010819404207528780544620200270347131833623889761 * 3874379873503310565707569 := rfl
  have hBridge15 : (q11EdgeS001G034082P03LogP2 * (q11EdgeS001G034082P03LogY ^ 2)) = N3.frac (150676722482333749979895296366314570676186499475940562592043865430161) (58157616584454605028476155645162052818729127921296389156030492047019301009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (58157616584454605028476155645162052818729127921296389156030492047019301009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (58157616584454605028476155645162052818729127921296389156030492047019301009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (150676722482333749979895296366314570676186499475940562592043865430161 : Int) * 58157616584454605028476155645162052818729127921296389156030492047019301009 = (150676722482333749979895296366314570676186499475940562592043865430161 : Int) * 58157616584454605028476155645162052818729127921296389156030492047019301009 := rfl
  have hBridge19 : (q11EdgeS001G034082P03LogP2 * (q11EdgeS001G034082P03LogY ^ 2)) = q11EdgeS001G034082P03LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G034082P03LogY ^ 2) 2 q11EdgeS001G034082P03LogP2 q11EdgeS001G034082P03LogP3 q11EdgeS001G034082P03LogP2_exact hBridge19
theorem q11EdgeS001G034082P03LogP4_exact : (q11EdgeS001G034082P03LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G034082P03LogP4 := by
  have hBridge1 : q11EdgeS001G034082P03LogP4 = N3.frac (8017916943786047263418180914566899485188773657456630202852148570387726419767119497592959681) (225324699185733269307818353374811322676435347951559126720620306433983494359954822040962259880637121) := rfl
  have hBridge2 : q11EdgeS001G034082P03LogP3 = N3.frac (150676722482333749979895296366314570676186499475940562592043865430161) (58157616584454605028476155645162052818729127921296389156030492047019301009) := rfl
  have hBridge3 : q11EdgeS001G034082P03LogY = N3.frac (-230678805639) (1968344449913) := rfl
  have hInt4 : (1968344449913 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1968344449913 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3874379873503310565707569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-230678805639 : Int) * (-230678805639 : Int) * (3874379873503310565707569 : Int) = (53212711371035538198321 : Int) * 1968344449913 * 1968344449913 := rfl
  have hBridge8 : (q11EdgeS001G034082P03LogY * q11EdgeS001G034082P03LogY) = N3.frac (53212711371035538198321) (3874379873503310565707569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G034082P03LogY ^ 2) = (q11EdgeS001G034082P03LogY * q11EdgeS001G034082P03LogY) := pow_two q11EdgeS001G034082P03LogY
  have hBridge10 : (q11EdgeS001G034082P03LogY ^ 2) = N3.frac (53212711371035538198321) (3874379873503310565707569) := hBridge9.trans hBridge8
  have hInt11 : (58157616584454605028476155645162052818729127921296389156030492047019301009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3874379873503310565707569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (225324699185733269307818353374811322676435347951559126720620306433983494359954822040962259880637121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (150676722482333749979895296366314570676186499475940562592043865430161 : Int) * (53212711371035538198321 : Int) * (225324699185733269307818353374811322676435347951559126720620306433983494359954822040962259880637121 : Int) = (8017916943786047263418180914566899485188773657456630202852148570387726419767119497592959681 : Int) * 58157616584454605028476155645162052818729127921296389156030492047019301009 * 3874379873503310565707569 := rfl
  have hBridge15 : (q11EdgeS001G034082P03LogP3 * (q11EdgeS001G034082P03LogY ^ 2)) = N3.frac (8017916943786047263418180914566899485188773657456630202852148570387726419767119497592959681) (225324699185733269307818353374811322676435347951559126720620306433983494359954822040962259880637121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (225324699185733269307818353374811322676435347951559126720620306433983494359954822040962259880637121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (225324699185733269307818353374811322676435347951559126720620306433983494359954822040962259880637121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8017916943786047263418180914566899485188773657456630202852148570387726419767119497592959681 : Int) * 225324699185733269307818353374811322676435347951559126720620306433983494359954822040962259880637121 = (8017916943786047263418180914566899485188773657456630202852148570387726419767119497592959681 : Int) * 225324699185733269307818353374811322676435347951559126720620306433983494359954822040962259880637121 := rfl
  have hBridge19 : (q11EdgeS001G034082P03LogP3 * (q11EdgeS001G034082P03LogY ^ 2)) = q11EdgeS001G034082P03LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G034082P03LogY ^ 2) 3 q11EdgeS001G034082P03LogP3 q11EdgeS001G034082P03LogP4 q11EdgeS001G034082P03LogP3_exact hBridge19
theorem q11EdgeS001G034082P03LogP5_exact : (q11EdgeS001G034082P03LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G034082P03LogP5 := by
  have hBridge1 : q11EdgeS001G034082P03LogP5 = N3.frac (426655100126622307327705642636949266417417637715414396375014037107857681651714314510850667934033597134276734895601) (872993479528392769167759293648135931735399271553008319474141308738316797078761937054971403210825885659967560191965892068849) := rfl
  have hBridge2 : q11EdgeS001G034082P03LogP4 = N3.frac (8017916943786047263418180914566899485188773657456630202852148570387726419767119497592959681) (225324699185733269307818353374811322676435347951559126720620306433983494359954822040962259880637121) := rfl
  have hBridge3 : q11EdgeS001G034082P03LogY = N3.frac (-230678805639) (1968344449913) := rfl
  have hInt4 : (1968344449913 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1968344449913 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3874379873503310565707569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-230678805639 : Int) * (-230678805639 : Int) * (3874379873503310565707569 : Int) = (53212711371035538198321 : Int) * 1968344449913 * 1968344449913 := rfl
  have hBridge8 : (q11EdgeS001G034082P03LogY * q11EdgeS001G034082P03LogY) = N3.frac (53212711371035538198321) (3874379873503310565707569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G034082P03LogY ^ 2) = (q11EdgeS001G034082P03LogY * q11EdgeS001G034082P03LogY) := pow_two q11EdgeS001G034082P03LogY
  have hBridge10 : (q11EdgeS001G034082P03LogY ^ 2) = N3.frac (53212711371035538198321) (3874379873503310565707569) := hBridge9.trans hBridge8
  have hInt11 : (225324699185733269307818353374811322676435347951559126720620306433983494359954822040962259880637121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3874379873503310565707569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (872993479528392769167759293648135931735399271553008319474141308738316797078761937054971403210825885659967560191965892068849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (8017916943786047263418180914566899485188773657456630202852148570387726419767119497592959681 : Int) * (53212711371035538198321 : Int) * (872993479528392769167759293648135931735399271553008319474141308738316797078761937054971403210825885659967560191965892068849 : Int) = (426655100126622307327705642636949266417417637715414396375014037107857681651714314510850667934033597134276734895601 : Int) * 225324699185733269307818353374811322676435347951559126720620306433983494359954822040962259880637121 * 3874379873503310565707569 := rfl
  have hBridge15 : (q11EdgeS001G034082P03LogP4 * (q11EdgeS001G034082P03LogY ^ 2)) = N3.frac (426655100126622307327705642636949266417417637715414396375014037107857681651714314510850667934033597134276734895601) (872993479528392769167759293648135931735399271553008319474141308738316797078761937054971403210825885659967560191965892068849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (872993479528392769167759293648135931735399271553008319474141308738316797078761937054971403210825885659967560191965892068849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (872993479528392769167759293648135931735399271553008319474141308738316797078761937054971403210825885659967560191965892068849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (426655100126622307327705642636949266417417637715414396375014037107857681651714314510850667934033597134276734895601 : Int) * 872993479528392769167759293648135931735399271553008319474141308738316797078761937054971403210825885659967560191965892068849 = (426655100126622307327705642636949266417417637715414396375014037107857681651714314510850667934033597134276734895601 : Int) * 872993479528392769167759293648135931735399271553008319474141308738316797078761937054971403210825885659967560191965892068849 := rfl
  have hBridge19 : (q11EdgeS001G034082P03LogP4 * (q11EdgeS001G034082P03LogY ^ 2)) = q11EdgeS001G034082P03LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G034082P03LogY ^ 2) 4 q11EdgeS001G034082P03LogP4 q11EdgeS001G034082P03LogP5 q11EdgeS001G034082P03LogP4_exact hBridge19
theorem q11EdgeS001G034082P03LogP6_exact : (q11EdgeS001G034082P03LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G034082P03LogP6 := by
  have hBridge1 : q11EdgeS001G034082P03LogP6 = N3.frac (22703474698018220946522224689057727268506170619347347765139624358870988162217774264972995546615015851266615626160334774450587209568485921) (3382308366784429318942755989327199451041039381969700016520184802431334731092700800653638197022445985157310288467293200226466344071547523374948418081) := rfl
  have hBridge2 : q11EdgeS001G034082P03LogP5 = N3.frac (426655100126622307327705642636949266417417637715414396375014037107857681651714314510850667934033597134276734895601) (872993479528392769167759293648135931735399271553008319474141308738316797078761937054971403210825885659967560191965892068849) := rfl
  have hBridge3 : q11EdgeS001G034082P03LogY = N3.frac (-230678805639) (1968344449913) := rfl
  have hInt4 : (1968344449913 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1968344449913 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3874379873503310565707569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-230678805639 : Int) * (-230678805639 : Int) * (3874379873503310565707569 : Int) = (53212711371035538198321 : Int) * 1968344449913 * 1968344449913 := rfl
  have hBridge8 : (q11EdgeS001G034082P03LogY * q11EdgeS001G034082P03LogY) = N3.frac (53212711371035538198321) (3874379873503310565707569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G034082P03LogY ^ 2) = (q11EdgeS001G034082P03LogY * q11EdgeS001G034082P03LogY) := pow_two q11EdgeS001G034082P03LogY
  have hBridge10 : (q11EdgeS001G034082P03LogY ^ 2) = N3.frac (53212711371035538198321) (3874379873503310565707569) := hBridge9.trans hBridge8
  have hInt11 : (872993479528392769167759293648135931735399271553008319474141308738316797078761937054971403210825885659967560191965892068849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3874379873503310565707569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3382308366784429318942755989327199451041039381969700016520184802431334731092700800653638197022445985157310288467293200226466344071547523374948418081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (426655100126622307327705642636949266417417637715414396375014037107857681651714314510850667934033597134276734895601 : Int) * (53212711371035538198321 : Int) * (3382308366784429318942755989327199451041039381969700016520184802431334731092700800653638197022445985157310288467293200226466344071547523374948418081 : Int) = (22703474698018220946522224689057727268506170619347347765139624358870988162217774264972995546615015851266615626160334774450587209568485921 : Int) * 872993479528392769167759293648135931735399271553008319474141308738316797078761937054971403210825885659967560191965892068849 * 3874379873503310565707569 := rfl
  have hBridge15 : (q11EdgeS001G034082P03LogP5 * (q11EdgeS001G034082P03LogY ^ 2)) = N3.frac (22703474698018220946522224689057727268506170619347347765139624358870988162217774264972995546615015851266615626160334774450587209568485921) (3382308366784429318942755989327199451041039381969700016520184802431334731092700800653638197022445985157310288467293200226466344071547523374948418081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3382308366784429318942755989327199451041039381969700016520184802431334731092700800653638197022445985157310288467293200226466344071547523374948418081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3382308366784429318942755989327199451041039381969700016520184802431334731092700800653638197022445985157310288467293200226466344071547523374948418081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (22703474698018220946522224689057727268506170619347347765139624358870988162217774264972995546615015851266615626160334774450587209568485921 : Int) * 3382308366784429318942755989327199451041039381969700016520184802431334731092700800653638197022445985157310288467293200226466344071547523374948418081 = (22703474698018220946522224689057727268506170619347347765139624358870988162217774264972995546615015851266615626160334774450587209568485921 : Int) * 3382308366784429318942755989327199451041039381969700016520184802431334731092700800653638197022445985157310288467293200226466344071547523374948418081 := rfl
  have hBridge19 : (q11EdgeS001G034082P03LogP5 * (q11EdgeS001G034082P03LogY ^ 2)) = q11EdgeS001G034082P03LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G034082P03LogY ^ 2) 5 q11EdgeS001G034082P03LogP5 q11EdgeS001G034082P03LogP6 q11EdgeS001G034082P03LogP5_exact hBridge19
def q11EdgeS001G034082P03LogPositive : QI := ⟨((316336010697 : Rat) / 274877906944), ((632672021397 : Rat) / 549755813888)⟩
theorem q11EdgeS001G034082P03LogPositive_exact : logPos q11EdgeS001G034082P03LogArgument q11EdgeS001G034082P03LogK = q11EdgeS001G034082P03LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G034082P03LogArgument q11EdgeS001G034082P03LogK q11EdgeS001G034082P03LogDown q11EdgeS001G034082P03LogUp q11EdgeS001G034082P03LogY q11EdgeS001G034082P03LogH0 q11EdgeS001G034082P03LogP6 q11EdgeS001G034082P03LogPositive
    q11EdgeS001G034082P03LogDown_exact q11EdgeS001G034082P03LogUp_exact q11EdgeS001G034082P03LogY_exact q11EdgeS001G034082P03LogH0_exact q11EdgeS001G034082P03LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G034082P03LogDown = N3.frac (868832822137) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G034082P03LogUp = N3.frac (434416411069) (549755813888) := rfl
  have hBridge6 : q11EdgeS001G034082P03LogY = N3.frac (-230678805639) (1968344449913) := rfl
  have hBridge7 : q11EdgeS001G034082P03LogH0 = N3.frac (337654030018623971812171155366241231813373790522535896266571868371295705585948244671507417988338740974408291033991703195011148) (336102489618431216129587328054532333718128719547908202997544403864251966875323345766163990236167965979087510673906868446506865) := rfl
  have hBridge8 : q11EdgeS001G034082P03LogP6 = N3.frac (22703474698018220946522224689057727268506170619347347765139624358870988162217774264972995546615015851266615626160334774450587209568485921) (3382308366784429318942755989327199451041039381969700016520184802431334731092700800653638197022445985157310288467293200226466344071547523374948418081) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (868832822137 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 868832822136 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G034082P03LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1968344449913 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1968344449912 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-230678805639 : Int) * 1 < (0 : Int) * 1968344449913 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 230678805638 rfl
  have hBridge16 : q11EdgeS001G034082P03LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS001G034082P03LogY) = N3.frac (230678805639) (1968344449913) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-230678805639) (1968344449913))
  have hInt18 : (1968344449913 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (336102489618431216129587328054532333718128719547908202997544403864251966875323345766163990236167965979087510673906868446506865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (661565470042380785378620182163193918878882216474254421879021877313972549264436628476106756889559137952179104659119730894932012054803152745 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-230678805639 : Int) * (337654030018623971812171155366241231813373790522535896266571868371295705585948244671507417988338740974408291033991703195011148 : Int) * (661565470042380785378620182163193918878882216474254421879021877313972549264436628476106756889559137952179104659119730894932012054803152745 : Int) = (-77889628363891230743886044563331232975465196144804758264277197756847213555456321742091877075278724797729495640460318443660551923930263572 : Int) * 1968344449913 * 336102489618431216129587328054532333718128719547908202997544403864251966875323345766163990236167965979087510673906868446506865 := rfl
  have hBridge22 : (q11EdgeS001G034082P03LogY * q11EdgeS001G034082P03LogH0) = N3.frac (-77889628363891230743886044563331232975465196144804758264277197756847213555456321742091877075278724797729495640460318443660551923930263572) (661565470042380785378620182163193918878882216474254421879021877313972549264436628476106756889559137952179104659119730894932012054803152745) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (661565470042380785378620182163193918878882216474254421879021877313972549264436628476106756889559137952179104659119730894932012054803152745 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (661565470042380785378620182163193918878882216474254421879021877313972549264436628476106756889559137952179104659119730894932012054803152745 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-77889628363891230743886044563331232975465196144804758264277197756847213555456321742091877075278724797729495640460318443660551923930263572 : Int) * (661565470042380785378620182163193918878882216474254421879021877313972549264436628476106756889559137952179104659119730894932012054803152745 : Int) = (-155779256727782461487772089126662465950930392289609516528554395513694427110912643484183754150557449595458991280920636887321103847860527144 : Int) * 1 * 661565470042380785378620182163193918878882216474254421879021877313972549264436628476106756889559137952179104659119730894932012054803152745 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS001G034082P03LogY * q11EdgeS001G034082P03LogH0)) = N3.frac (-155779256727782461487772089126662465950930392289609516528554395513694427110912643484183754150557449595458991280920636887321103847860527144) (661565470042380785378620182163193918878882216474254421879021877313972549264436628476106756889559137952179104659119730894932012054803152745) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1968344449913 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (3382308366784429318942755989327199451041039381969700016520184802431334731092700800653638197022445985157310288467293200226466344071547523374948418081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (6657547901654434968448008268548432502428210237490918669451050167402808146227033934872080147760271557168221282523809582091849263045318398612100353232395488076953 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (230678805639 : Int) * (22703474698018220946522224689057727268506170619347347765139624358870988162217774264972995546615015851266615626160334774450587209568485921 : Int) * (6657547901654434968448008268548432502428210237490918669451050167402808146227033934872080147760271557168221282523809582091849263045318398612100353232395488076953 : Int) = (5237210427194099408203358882041034678622805298172599088144784427177470663748103752860881725281217805913235757996360149286659909925468124829866908519 : Int) * 1968344449913 * 3382308366784429318942755989327199451041039381969700016520184802431334731092700800653638197022445985157310288467293200226466344071547523374948418081 := rfl
  have hBridge32 : ((-q11EdgeS001G034082P03LogY) * q11EdgeS001G034082P03LogP6) = N3.frac (5237210427194099408203358882041034678622805298172599088144784427177470663748103752860881725281217805913235757996360149286659909925468124829866908519) (6657547901654434968448008268548432502428210237490918669451050167402808146227033934872080147760271557168221282523809582091849263045318398612100353232395488076953) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1968344449913 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1968344449913 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3874379873503310565707569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-230678805639 : Int) * (-230678805639 : Int) * (3874379873503310565707569 : Int) = (53212711371035538198321 : Int) * 1968344449913 * 1968344449913 := rfl
  have hBridge37 : (q11EdgeS001G034082P03LogY * q11EdgeS001G034082P03LogY) = N3.frac (53212711371035538198321) (3874379873503310565707569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS001G034082P03LogY ^ 2) = (q11EdgeS001G034082P03LogY * q11EdgeS001G034082P03LogY) := pow_two q11EdgeS001G034082P03LogY
  have hBridge39 : (q11EdgeS001G034082P03LogY ^ 2) = N3.frac (53212711371035538198321) (3874379873503310565707569) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3874379873503310565707569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3874379873503310565707569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3874379873503310565707569 - (53212711371035538198321 : Int) * 1) * (3874379873503310565707569 : Int) = (3821167162132275027509248 : Int) * 1 * 3874379873503310565707569 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS001G034082P03LogY ^ 2)) = N3.frac (3821167162132275027509248) (3874379873503310565707569) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (6657547901654434968448008268548432502428210237490918669451050167402808146227033934872080147760271557168221282523809582091849263045318398612100353232395488076953 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3874379873503310565707569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (6566109739549477392565136828495675968490778040024359862422331412222708556901394905383094334992162215326088326725207655022034466431712266025350414217959467646976 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3821167162132275027509248 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (5237210427194099408203358882041034678622805298172599088144784427177470663748103752860881725281217805913235757996360149286659909925468124829866908519 : Int) * 3874379873503310565707569 * (6566109739549477392565136828495675968490778040024359862422331412222708556901394905383094334992162215326088326725207655022034466431712266025350414217959467646976 : Int) = (5237210427194099408203358882041034678622805298172599088144784427177470663748103752860881725281217805913235757996360149286659909925468124829866908519 : Int) * 6657547901654434968448008268548432502428210237490918669451050167402808146227033934872080147760271557168221282523809582091849263045318398612100353232395488076953 * (3821167162132275027509248 : Int) := rfl
  have hBridge50 : (((-q11EdgeS001G034082P03LogY) * q11EdgeS001G034082P03LogP6) / ((1 : Rat) - (q11EdgeS001G034082P03LogY ^ 2))) = N3.frac (5237210427194099408203358882041034678622805298172599088144784427177470663748103752860881725281217805913235757996360149286659909925468124829866908519) (6566109739549477392565136828495675968490778040024359862422331412222708556901394905383094334992162215326088326725207655022034466431712266025350414217959467646976) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (6566109739549477392565136828495675968490778040024359862422331412222708556901394905383094334992162215326088326725207655022034466431712266025350414217959467646976 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (3283054869774738696282568414247837984245389020012179931211165706111354278450697452691547167496081107663044163362603827511017233215856133012675207108979733823488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (5237210427194099408203358882041034678622805298172599088144784427177470663748103752860881725281217805913235757996360149286659909925468124829866908519 : Int) * (3283054869774738696282568414247837984245389020012179931211165706111354278450697452691547167496081107663044163362603827511017233215856133012675207108979733823488 : Int) = (5237210427194099408203358882041034678622805298172599088144784427177470663748103752860881725281217805913235757996360149286659909925468124829866908519 : Int) * 1 * 6566109739549477392565136828495675968490778040024359862422331412222708556901394905383094334992162215326088326725207655022034466431712266025350414217959467646976 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS001G034082P03LogY) * q11EdgeS001G034082P03LogP6) / ((1 : Rat) - (q11EdgeS001G034082P03LogY ^ 2)))) = N3.frac (5237210427194099408203358882041034678622805298172599088144784427177470663748103752860881725281217805913235757996360149286659909925468124829866908519) (3283054869774738696282568414247837984245389020012179931211165706111354278450697452691547167496081107663044163362603827511017233215856133012675207108979733823488) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS001G034082P03LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS001G034082P03LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS001G034082P03LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS001G034082P03LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((434416411069 : Int) * 1099511627776 - (868832822137 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS001G034082P03LogUp - q11EdgeS001G034082P03LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (868832822137 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (868832822137 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (868832822137 : Int) = (1 : Int) * 1099511627776 * (868832822137 : Int) := rfl
  have hBridge77 : ((q11EdgeS001G034082P03LogUp - q11EdgeS001G034082P03LogDown) / q11EdgeS001G034082P03LogDown) = N3.frac (1) (868832822137) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (661565470042380785378620182163193918878882216474254421879021877313972549264436628476106756889559137952179104659119730894932012054803152745 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (3283054869774738696282568414247837984245389020012179931211165706111354278450697452691547167496081107663044163362603827511017233215856133012675207108979733823488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (25795431119658661185077323254804441304785199442952842316659159119446355044969765699719299173183494417352489854991887216157992546696012473671019484427697908613120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-155779256727782461487772089126662465950930392289609516528554395513694427110912643484183754150557449595458991280920636887321103847860527144 : Int) * 3283054869774738696282568414247837984245389020012179931211165706111354278450697452691547167496081107663044163362603827511017233215856133012675207108979733823488 - (5237210427194099408203358882041034678622805298172599088144784427177470663748103752860881725281217805913235757996360149286659909925468124829866908519 : Int) * 661565470042380785378620182163193918878882216474254421879021877313972549264436628476106756889559137952179104659119730894932012054803152745) * (25795431119658661185077323254804441304785199442952842316659159119446355044969765699719299173183494417352489854991887216157992546696012473671019484427697908613120 : Int) = (-6074067146465390534842667956416201388730720000147897389969482487719707104063514852712914583189632972850658945457193914043666690907562100735154167312664368720279 : Int) * 661565470042380785378620182163193918878882216474254421879021877313972549264436628476106756889559137952179104659119730894932012054803152745 * 3283054869774738696282568414247837984245389020012179931211165706111354278450697452691547167496081107663044163362603827511017233215856133012675207108979733823488 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS001G034082P03LogY * q11EdgeS001G034082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS001G034082P03LogY) * q11EdgeS001G034082P03LogP6) / ((1 : Rat) - (q11EdgeS001G034082P03LogY ^ 2))))) = N3.frac (-6074067146465390534842667956416201388730720000147897389969482487719707104063514852712914583189632972850658945457193914043666690907562100735154167312664368720279) (25795431119658661185077323254804441304785199442952842316659159119446355044969765699719299173183494417352489854991887216157992546696012473671019484427697908613120) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS001G034082P03LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (25795431119658661185077323254804441304785199442952842316659159119446355044969765699719299173183494417352489854991887216157992546696012473671019484427697908613120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (2460044013944498175151569676857418184736747688575062019029537116951594833847977228137903134649609987006424890040577623000907187146760222785093258326310912000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-6074067146465390534842667956416201388730720000147897389969482487719707104063514852712914583189632972850658945457193914043666690907562100735154167312664368720279 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 25795431119658661185077323254804441304785199442952842316659159119446355044969765699719299173183494417352489854991887216157992546696012473671019484427697908613120) * (2460044013944498175151569676857418184736747688575062019029537116951594833847977228137903134649609987006424890040577623000907187146760222785093258326310912000000000000000000000 : Int) = (2831076961266895094954042531301519188023304732852964121741963816089056883913657263002993798449129252831061551414369708165152620701967661193769997655790539924744693299289182233 : Int) * 25795431119658661185077323254804441304785199442952842316659159119446355044969765699719299173183494417352489854991887216157992546696012473671019484427697908613120 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS001G034082P03LogY * q11EdgeS001G034082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS001G034082P03LogY) * q11EdgeS001G034082P03LogP6) / ((1 : Rat) - (q11EdgeS001G034082P03LogY ^ 2))))) + ((q11EdgeS001G034082P03LogK : Rat) * L2.lo)) = N3.frac (2831076961266895094954042531301519188023304732852964121741963816089056883913657263002993798449129252831061551414369708165152620701967661193769997655790539924744693299289182233) (2460044013944498175151569676857418184736747688575062019029537116951594833847977228137903134649609987006424890040577623000907187146760222785093258326310912000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (661565470042380785378620182163193918878882216474254421879021877313972549264436628476106756889559137952179104659119730894932012054803152745 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (3283054869774738696282568414247837984245389020012179931211165706111354278450697452691547167496081107663044163362603827511017233215856133012675207108979733823488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (180568017837610628295541262783631089133496396100669896216614113836124485314788359898035094212284460921467428984943210513105947826872087315697136390993885360291840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-155779256727782461487772089126662465950930392289609516528554395513694427110912643484183754150557449595458991280920636887321103847860527144 : Int) * 3283054869774738696282568414247837984245389020012179931211165706111354278450697452691547167496081107663044163362603827511017233215856133012675207108979733823488 + (5237210427194099408203358882041034678622805298172599088144784427177470663748103752860881725281217805913235757996360149286659909925468124829866908519 : Int) * 661565470042380785378620182163193918878882216474254421879021877313972549264436628476106756889559137952179104659119730894932012054803152745) * (180568017837610628295541262783631089133496396100669896216614113836124485314788359898035094212284460921467428984943210513105947826872087315697136390993885360291840 : Int) = (-42518470024681640596907324760011040244090526186386773146987391514342023441455082195978110669512733820173678659549901464926067219931402115054277677457365221104863 : Int) * 661565470042380785378620182163193918878882216474254421879021877313972549264436628476106756889559137952179104659119730894932012054803152745 * 3283054869774738696282568414247837984245389020012179931211165706111354278450697452691547167496081107663044163362603827511017233215856133012675207108979733823488 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS001G034082P03LogY * q11EdgeS001G034082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS001G034082P03LogY) * q11EdgeS001G034082P03LogP6) / ((1 : Rat) - (q11EdgeS001G034082P03LogY ^ 2))))) = N3.frac (-42518470024681640596907324760011040244090526186386773146987391514342023441455082195978110669512733820173678659549901464926067219931402115054277677457365221104863) (180568017837610628295541262783631089133496396100669896216614113836124485314788359898035094212284460921467428984943210513105947826872087315697136390993885360291840) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (180568017837610628295541262783631089133496396100669896216614113836124485314788359898035094212284460921467428984943210513105947826872087315697136390993885360291840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (868832822137 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (180568017837610628295541262783631089133496396100669896216614113836124485314788359898035094212284460921467428984943210513105947826872087315697136390993885360291840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-42518470024681640596907324760011040244090526186386773146987391514342023441455082195978110669512733820173678659549901464926067219931402115054277677457365221104863 : Int) * 868832822137 + (1 : Int) * 180568017837610628295541262783631089133496396100669896216614113836124485314788359898035094212284460921467428984943210513105947826872087315697136390993885360291840) * (180568017837610628295541262783631089133496396100669896216614113836124485314788359898035094212284460921467428984943210513105947826872087315697136390993885360291840 : Int) = (-42518470024473812332093983999714448250673640761637726209036824004914546534920167531900761792700344821719166810855954097323197791097240465396212686316247588920543 : Int) * 180568017837610628295541262783631089133496396100669896216614113836124485314788359898035094212284460921467428984943210513105947826872087315697136390993885360291840 * 868832822137 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS001G034082P03LogY * q11EdgeS001G034082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS001G034082P03LogY) * q11EdgeS001G034082P03LogP6) / ((1 : Rat) - (q11EdgeS001G034082P03LogY ^ 2))))) + ((q11EdgeS001G034082P03LogUp - q11EdgeS001G034082P03LogDown) / q11EdgeS001G034082P03LogDown)) = N3.frac (-42518470024473812332093983999714448250673640761637726209036824004914546534920167531900761792700344821719166810855954097323197791097240465396212686316247588920543) (180568017837610628295541262783631089133496396100669896216614113836124485314788359898035094212284460921467428984943210513105947826872087315697136390993885360291840) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS001G034082P03LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (180568017837610628295541262783631089133496396100669896216614113836124485314788359898035094212284460921467428984943210513105947826872087315697136390993885360291840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (17220308097611487226060987738001927293157233820025434133206759818661163836935840596965321942547269909044974230284043361006350310027321559495652808284176384000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-42518470024473812332093983999714448250673640761637726209036824004914546534920167531900761792700344821719166810855954097323197791097240465396212686316247588920543 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 180568017837610628295541262783631089133496396100669896216614113836124485314788359898035094212284460921467428984943210513105947826872087315697136390993885360291840) * (17220308097611487226060987738001927293157233820025434133206759818661163836935840596965321942547269909044974230284043361006350310027321559495652808284176384000000000000000000000 : Int) = (19817538728943026236364644510461397897156068478954972952212872288769022632925315870237903120464158400267824154785171642346784506949294244961774655805628075618919437337080909649 : Int) * 180568017837610628295541262783631089133496396100669896216614113836124485314788359898035094212284460921467428984943210513105947826872087315697136390993885360291840 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS001G034082P03LogY * q11EdgeS001G034082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS001G034082P03LogY) * q11EdgeS001G034082P03LogP6) / ((1 : Rat) - (q11EdgeS001G034082P03LogY ^ 2))))) + ((q11EdgeS001G034082P03LogUp - q11EdgeS001G034082P03LogDown) / q11EdgeS001G034082P03LogDown)) + ((q11EdgeS001G034082P03LogK : Rat) * L2.hi)) = N3.frac (19817538728943026236364644510461397897156068478954972952212872288769022632925315870237903120464158400267824154785171642346784506949294244961774655805628075618919437337080909649) (17220308097611487226060987738001927293157233820025434133206759818661163836935840596965321942547269909044974230284043361006350310027321559495652808284176384000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (2460044013944498175151569676857418184736747688575062019029537116951594833847977228137903134649609987006424890040577623000907187146760222785093258326310912000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1265344042788 : Int) * 2460044013944498175151569676857418184736747688575062019029537116951594833847977228137903134649609987006424890040577623000907187146760222785093258326310912000000000000000000000 ≤ (2831076961266895094954042531301519188023304732852964121741963816089056883913657263002993798449129252831061551414369708165152620701967661193769997655790539924744693299289182233 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 745161438173687924032505362457034873764031806368584127138659047188918233610111719359944323929322635248706047037799451645887949916261080452068804838651614719328700753728503808 rfl
  have hInt115 : (2831076961266895094954042531301519188023304732852964121741963816089056883913657263002993798449129252831061551414369708165152620701967661193769997655790539924744693299289182233 : Int) * 1099511627776 < ((1265344042788 : Int)+1) * 2460044013944498175151569676857418184736747688575062019029537116951594833847977228137903134649609987006424890040577623000907187146760222785093258326310912000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1714882575770810251119064314400383310972715882206477891890878069762676600237865508777958810720287351757718843002778171355019237230499142333024453487659297280671299246271496191 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS001G034082P03LogY * q11EdgeS001G034082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS001G034082P03LogY) * q11EdgeS001G034082P03LogP6) / ((1 : Rat) - (q11EdgeS001G034082P03LogY ^ 2))))) + ((q11EdgeS001G034082P03LogK : Rat) * L2.lo))) = N3.frac (1265344042788) 1099511627776 := root129_rdn_cert (1265344042788 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (17220308097611487226060987738001927293157233820025434133206759818661163836935840596965321942547269909044974230284043361006350310027321559495652808284176384000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1265344042794 : Int)-1) * 17220308097611487226060987738001927293157233820025434133206759818661163836935840596965321942547269909044974230284043361006350310027321559495652808284176384000000000000000000000 < (19817538728943026236364644510461397897156068478954972952212872288769022632925315870237903120464158400267824154785171642346784506949294244961774655805628075618919437337080909649 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1314707447477877210835301565270767568536921900850313183966184361371026802327858346982036128454400579460652929981451679356110794670936159544746744948528696699861772386774810623 rfl
  have hInt119 : (19817538728943026236364644510461397897156068478954972952212872288769022632925315870237903120464158400267824154785171642346784506949294244961774655805628075618919437337080909649 : Int) * 1099511627776 ≤ (1265344042794 : Int) * 17220308097611487226060987738001927293157233820025434133206759818661163836935840596965321942547269909044974230284043361006350310027321559495652808284176384000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 15905600650133610015225686172731159724620311919175120949240575457290137034607982249983285814092869329584321300302591681650239515356385399950906063335647687300138227613225189376 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS001G034082P03LogY * q11EdgeS001G034082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS001G034082P03LogY) * q11EdgeS001G034082P03LogP6) / ((1 : Rat) - (q11EdgeS001G034082P03LogY ^ 2))))) + ((q11EdgeS001G034082P03LogUp - q11EdgeS001G034082P03LogDown) / q11EdgeS001G034082P03LogDown)) + ((q11EdgeS001G034082P03LogK : Rat) * L2.hi))) = N3.frac (1265344042794) 1099511627776 := root129_rup_cert (1265344042794 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS001G034082P03LogPositive.lo = N3.frac (316336010697) (274877906944) := rfl
  have hBridge122 : q11EdgeS001G034082P03LogPositive.hi = N3.frac (632672021397) (549755813888) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1265344042788 : Int) * 274877906944 = (316336010697 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS001G034082P03LogY * q11EdgeS001G034082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS001G034082P03LogY) * q11EdgeS001G034082P03LogP6) / ((1 : Rat) - (q11EdgeS001G034082P03LogY ^ 2))))) + ((q11EdgeS001G034082P03LogK : Rat) * L2.lo))) = q11EdgeS001G034082P03LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1265344042794 : Int) * 549755813888 = (632672021397 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS001G034082P03LogY * q11EdgeS001G034082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS001G034082P03LogY) * q11EdgeS001G034082P03LogP6) / ((1 : Rat) - (q11EdgeS001G034082P03LogY ^ 2))))) + ((q11EdgeS001G034082P03LogUp - q11EdgeS001G034082P03LogDown) / q11EdgeS001G034082P03LogDown)) + ((q11EdgeS001G034082P03LogK : Rat) * L2.hi))) = q11EdgeS001G034082P03LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS001G034082P03LogValue : QI := ⟨((316336010697 : Rat) / 274877906944), ((632672021397 : Rat) / 549755813888)⟩
theorem q11EdgeS001G034082P03LogValue_exact : logI q11EdgeS001G034082P03LogArgument = q11EdgeS001G034082P03LogValue := by
  refine q11LogI082_exact q11EdgeS001G034082P03LogArgument q11EdgeS001G034082P03LogK q11EdgeS001G034082P03LogPositive q11EdgeS001G034082P03LogValue q11EdgeS001G034082P03LogK_exact q11EdgeS001G034082P03LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G034082P03LogArgument = N3.frac (7953786700483390428309021322679247466401) (2516387715566996710177045629889126562500) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (2516387715566996710177045629889126562500 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2516387715566996710177045629889126562499 rfl
  have hInt7 : (0 : Int) * 2516387715566996710177045629889126562500 < (7953786700483390428309021322679247466401 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7953786700483390428309021322679247466400 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G034082P03LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G034082P03LogPositive.lo = N3.frac (316336010697) (274877906944) := rfl
  have hBridge10 : q11EdgeS001G034082P03LogPositive.hi = N3.frac (632672021397) (549755813888) := rfl
  have hBridge11 : q11EdgeS001G034082P03LogValue.lo = N3.frac (316336010697) (274877906944) := rfl
  have hBridge12 : q11EdgeS001G034082P03LogValue.hi = N3.frac (632672021397) (549755813888) := rfl
  have hInt13 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (316336010697 : Int) * 274877906944 = (316336010697 : Int) * 274877906944 := rfl
  have hBridge16 : q11EdgeS001G034082P03LogPositive.lo = q11EdgeS001G034082P03LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (632672021397 : Int) * 549755813888 = (632672021397 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS001G034082P03LogPositive.hi = q11EdgeS001G034082P03LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G034082P03AtanMagnitude : Rat := ((29647723311642777317 : Rat) / 2183249932500000000)
def q11EdgeS001G034082P03AtanReduced : Rat := ((2183249932500000000 : Rat) / 29647723311642777317)
def q11EdgeS001G034082P03AtanRatio : Rat := ((2183249932500000000 : Rat) / 29647723311642777317)
def q11EdgeS001G034082P03AtanDown : Rat := ((10120965537 : Rat) / 137438953472)
def q11EdgeS001G034082P03AtanUp : Rat := ((80967724297 : Rat) / 1099511627776)
def q11EdgeS001G034082P03AtanIndex : Nat := 0
theorem q11EdgeS001G034082P03AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G034082P03AtanArgument = q11EdgeS001G034082P03AtanMagnitude := by
  have hBridge1 : q11EdgeS001G034082P03AtanArgument = N3.frac (29647723311642777317) (2183249932500000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (2183249932500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2183249932499999999 rfl
  have hInt5 : (0 : Int) * 2183249932500000000 ≤ (29647723311642777317 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 29647723311642777317 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G034082P03AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G034082P03AtanMagnitude = N3.frac (29647723311642777317) (2183249932500000000) := rfl
  have hInt8 : (2183249932500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (2183249932500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (29647723311642777317 : Int) * 2183249932500000000 = (29647723311642777317 : Int) * 2183249932500000000 := rfl
  have hBridge11 : q11EdgeS001G034082P03AtanArgument = q11EdgeS001G034082P03AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G034082P03AtanReduced_exact : q11AtanPArg082 q11EdgeS001G034082P03AtanMagnitude = q11EdgeS001G034082P03AtanReduced := by
  have hBridge1 : q11EdgeS001G034082P03AtanMagnitude = N3.frac (29647723311642777317) (2183249932500000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (2183249932500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2183249932499999999 rfl
  have hInt5 : (1 : Int) * 2183249932500000000 < (29647723311642777317 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 27464473379142777316 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G034082P03AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (2183249932500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (29647723311642777317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (29647723311642777317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 2183249932500000000 * (29647723311642777317 : Int) = (2183249932500000000 : Int) * 1 * (29647723311642777317 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G034082P03AtanMagnitude) = N3.frac (2183249932500000000) (29647723311642777317) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G034082P03AtanReduced = N3.frac (2183249932500000000) (29647723311642777317) := rfl
  have hInt14 : (29647723311642777317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (29647723311642777317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2183249932500000000 : Int) * 29647723311642777317 = (2183249932500000000 : Int) * 29647723311642777317 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G034082P03AtanMagnitude) = q11EdgeS001G034082P03AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G034082P03AtanIndex_exact : atIdx q11EdgeS001G034082P03AtanReduced = q11EdgeS001G034082P03AtanIndex := by
  have hBridge1 : q11EdgeS001G034082P03AtanReduced = N3.frac (2183249932500000000) (29647723311642777317) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (29647723311642777317 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 29647723311642777316 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (2183249932500000000 : Int) * 8 < (1 : Int) * 29647723311642777317 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12181723851642777316 rfl
  have hBridge13 : q11EdgeS001G034082P03AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS001G034082P03AtanIndex]
theorem q11EdgeS001G034082P03AtanRatio_exact : (q11EdgeS001G034082P03AtanReduced - (q11EdgeS001G034082P03AtanIndex : Rat) / 4) / (1 + q11EdgeS001G034082P03AtanReduced * ((q11EdgeS001G034082P03AtanIndex : Rat) / 4)) = q11EdgeS001G034082P03AtanRatio := by
  have hBridge1 : q11EdgeS001G034082P03AtanReduced = N3.frac (2183249932500000000) (29647723311642777317) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS001G034082P03AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS001G034082P03AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS001G034082P03AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G034082P03AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (29647723311642777317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (29647723311642777317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((2183249932500000000 : Int) * 1 - (0 : Int) * 29647723311642777317) * (29647723311642777317 : Int) = (2183249932500000000 : Int) * 29647723311642777317 * 1 := rfl
  have hBridge16 : (q11EdgeS001G034082P03AtanReduced - ((q11EdgeS001G034082P03AtanIndex : Rat) / (4 : Rat))) = N3.frac (2183249932500000000) (29647723311642777317) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (29647723311642777317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2183249932500000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 29647723311642777317 * 1 := rfl
  have hBridge22 : (q11EdgeS001G034082P03AtanReduced * ((q11EdgeS001G034082P03AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G034082P03AtanReduced * ((q11EdgeS001G034082P03AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (29647723311642777317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (29647723311642777317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (2183249932500000000 : Int) * 1 * (29647723311642777317 : Int) = (2183249932500000000 : Int) * 29647723311642777317 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G034082P03AtanReduced - ((q11EdgeS001G034082P03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G034082P03AtanReduced * ((q11EdgeS001G034082P03AtanIndex : Rat) / (4 : Rat))))) = N3.frac (2183249932500000000) (29647723311642777317) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G034082P03AtanRatio = N3.frac (2183249932500000000) (29647723311642777317) := rfl
  have hInt35 : (29647723311642777317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (29647723311642777317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (2183249932500000000 : Int) * 29647723311642777317 = (2183249932500000000 : Int) * 29647723311642777317 := rfl
  have hBridge38 : ((q11EdgeS001G034082P03AtanReduced - ((q11EdgeS001G034082P03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G034082P03AtanReduced * ((q11EdgeS001G034082P03AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G034082P03AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G034082P03AtanDown_exact : rdn q11EdgeS001G034082P03AtanRatio = q11EdgeS001G034082P03AtanDown := by
  have hBridge1 : q11EdgeS001G034082P03AtanRatio = N3.frac (2183249932500000000) (29647723311642777317) := rfl
  have hInt2 : 0 < (29647723311642777317 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (80967724296 : Int) * 29647723311642777317 ≤ (2183249932500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 23732644477421406168 rfl
  have hInt4 : (2183249932500000000 : Int) * 1099511627776 < ((80967724296 : Int)+1) * 29647723311642777317 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5915078834221371148 rfl
  have hBridge5 : (rdn q11EdgeS001G034082P03AtanRatio) = N3.frac (80967724296) 1099511627776 := root129_rdn_cert (80967724296 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G034082P03AtanDown = N3.frac (10120965537) (137438953472) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (80967724296 : Int) * 137438953472 = (10120965537 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G034082P03AtanRatio) = q11EdgeS001G034082P03AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G034082P03AtanUp_exact : rup q11EdgeS001G034082P03AtanRatio = q11EdgeS001G034082P03AtanUp := by
  have hBridge1 : q11EdgeS001G034082P03AtanRatio = N3.frac (2183249932500000000) (29647723311642777317) := rfl
  have hInt2 : 0 < (29647723311642777317 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((80967724297 : Int)-1) * 29647723311642777317 < (2183249932500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 23732644477421406167 rfl
  have hInt4 : (2183249932500000000 : Int) * 1099511627776 ≤ (80967724297 : Int) * 29647723311642777317 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5915078834221371149 rfl
  have hBridge5 : (rup q11EdgeS001G034082P03AtanRatio) = N3.frac (80967724297) 1099511627776 := root129_rup_cert (80967724297 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G034082P03AtanUp = N3.frac (80967724297) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (80967724297 : Int) * 1099511627776 = (80967724297 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G034082P03AtanRatio) = q11EdgeS001G034082P03AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G034082P03AtanH0 : Rat := ((924221212185350529521931628713800821541557028370969262057572082877129989640204862293539310386482656042280711398173 : Rat) / (385 * 2 ^ 370))
def q11EdgeS001G034082P03AtanH1 : Rat := ((48857310145893167013858337044693504685432234150775059104294555881747276045894579421574407529 : Rat) / (1155 * 2 ^ 296))
def q11EdgeS001G034082P03AtanH2 : Rat := ((516977183475406912674433772980900832490035848688928759350990154251933 : Rat) / (385 * 2 ^ 222))
def q11EdgeS001G034082P03AtanH3 : Rat := ((3908450267122278954321330644385793574722725255 : Rat) / (77 * 2 ^ 148))
def q11EdgeS001G034082P03AtanH4 : Rat := ((206862219755654114117303 : Rat) / (99 * 2 ^ 74))
def q11EdgeS001G034082P03AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G034082P03AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G034082P03AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G034082P03AtanP1 : Rat := ((102433943401141698369 : Rat) / (1 * 2 ^ 74))
def q11EdgeS001G034082P03AtanP2 : Rat := ((10492712760708300892221340104365777260161 : Rat) / (1 * 2 ^ 148))
def q11EdgeS001G034082P03AtanP3 : Rat := ((1074809945054831350549256406936164469548487646564743102377409 : Rat) / (1 * 2 ^ 222))
def q11EdgeS001G034082P03AtanP4 : Rat := ((110097021078730813219962170268678591980782626405811357896967534597538887877745921 : Rat) / (1 * 2 ^ 296))
def q11EdgeS001G034082P03AtanP5 : Rat := ((11277672025813016654606922289486260131788632081205902069806166630034483324463933010998967789402102849 : Rat) / (1 * 2 ^ 370))
def q11EdgeS001G034082P03AtanP6 : Rat := ((1155216417988769586739250474062968544931329488410042382664321575498192429494034945415358014116020903661288662907873553281 : Rat) / (1 * 2 ^ 444))
theorem q11EdgeS001G034082P03AtanH6_exact : hsum (-q11EdgeS001G034082P03AtanDown ^ 2) 6 0 = q11EdgeS001G034082P03AtanH6 := by
  have hBridge1 : q11EdgeS001G034082P03AtanDown = N3.frac (10120965537) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (10120965537 : Int) * (10120965537 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (102433943401141698369 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS001G034082P03AtanDown * q11EdgeS001G034082P03AtanDown) = N3.frac (102433943401141698369) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G034082P03AtanDown ^ 2) = (q11EdgeS001G034082P03AtanDown * q11EdgeS001G034082P03AtanDown) := pow_two q11EdgeS001G034082P03AtanDown
  have hBridge8 : (q11EdgeS001G034082P03AtanDown ^ 2) = N3.frac (102433943401141698369) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G034082P03AtanDown ^ 2)) = N3.frac (-102433943401141698369) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (102433943401141698369) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G034082P03AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G034082P03AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G034082P03AtanH5_exact : hsum (-q11EdgeS001G034082P03AtanDown ^ 2) 5 1 = q11EdgeS001G034082P03AtanH5 := by
  have hBridge1 : q11EdgeS001G034082P03AtanDown = N3.frac (10120965537) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (10120965537 : Int) * (10120965537 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (102433943401141698369 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS001G034082P03AtanDown * q11EdgeS001G034082P03AtanDown) = N3.frac (102433943401141698369) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G034082P03AtanDown ^ 2) = (q11EdgeS001G034082P03AtanDown * q11EdgeS001G034082P03AtanDown) := pow_two q11EdgeS001G034082P03AtanDown
  have hBridge8 : (q11EdgeS001G034082P03AtanDown ^ 2) = N3.frac (102433943401141698369) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G034082P03AtanDown ^ 2)) = N3.frac (-102433943401141698369) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (102433943401141698369) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G034082P03AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G034082P03AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-102433943401141698369 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G034082P03AtanDown ^ 2)) * q11EdgeS001G034082P03AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G034082P03AtanDown ^ 2)) * q11EdgeS001G034082P03AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G034082P03AtanDown ^ 2)) * q11EdgeS001G034082P03AtanH6)) = q11EdgeS001G034082P03AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G034082P03AtanDown ^ 2) 5 0 q11EdgeS001G034082P03AtanH6 q11EdgeS001G034082P03AtanH5 q11EdgeS001G034082P03AtanH6_exact hBridge33
private theorem root158SharedFracBridge_ef05dcfdba68100f : q11EdgeS001G034082P03AtanH4 = N3.frac (206862219755654114117303) (((99 * 2 ^ 74 : Nat) : Int)) := by simp only [q11EdgeS001G034082P03AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G034082P03AtanH4_exact : hsum (-q11EdgeS001G034082P03AtanDown ^ 2) 4 2 = q11EdgeS001G034082P03AtanH4 := by
  have hBridge1 : q11EdgeS001G034082P03AtanDown = N3.frac (10120965537) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (10120965537 : Int) * (10120965537 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (102433943401141698369 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS001G034082P03AtanDown * q11EdgeS001G034082P03AtanDown) = N3.frac (102433943401141698369) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G034082P03AtanDown ^ 2) = (q11EdgeS001G034082P03AtanDown * q11EdgeS001G034082P03AtanDown) := pow_two q11EdgeS001G034082P03AtanDown
  have hBridge8 : (q11EdgeS001G034082P03AtanDown ^ 2) = N3.frac (102433943401141698369) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G034082P03AtanDown ^ 2)) = N3.frac (-102433943401141698369) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (102433943401141698369) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G034082P03AtanH4 = N3.frac (206862219755654114117303) (((99 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_ef05dcfdba68100f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G034082P03AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-102433943401141698369 : Int) * (1 : Int) * (((11 * 2 ^ 74 : Nat) : Int) : Int) = (-102433943401141698369 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G034082P03AtanDown ^ 2)) * q11EdgeS001G034082P03AtanH5) = N3.frac (-102433943401141698369) (((11 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 74 : Nat) : Int) + (-102433943401141698369 : Int) * 9) * (((99 * 2 ^ 74 : Nat) : Int) : Int) = (206862219755654114117303 : Int) * 9 * ((11 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G034082P03AtanDown ^ 2)) * q11EdgeS001G034082P03AtanH5)) = N3.frac (206862219755654114117303) (((99 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (206862219755654114117303 : Int) * ((99 * 2 ^ 74 : Nat) : Int) = (206862219755654114117303 : Int) * ((99 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G034082P03AtanDown ^ 2)) * q11EdgeS001G034082P03AtanH5)) = q11EdgeS001G034082P03AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G034082P03AtanDown ^ 2) 4 1 q11EdgeS001G034082P03AtanH5 q11EdgeS001G034082P03AtanH4 q11EdgeS001G034082P03AtanH5_exact hBridge33
private theorem root158SharedFracBridge_1e1bd75404a139e2 : q11EdgeS001G034082P03AtanH3 = N3.frac (3908450267122278954321330644385793574722725255) (((77 * 2 ^ 148 : Nat) : Int)) := by simp only [q11EdgeS001G034082P03AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G034082P03AtanH3_exact : hsum (-q11EdgeS001G034082P03AtanDown ^ 2) 3 3 = q11EdgeS001G034082P03AtanH3 := by
  have hBridge1 : q11EdgeS001G034082P03AtanDown = N3.frac (10120965537) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (10120965537 : Int) * (10120965537 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (102433943401141698369 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS001G034082P03AtanDown * q11EdgeS001G034082P03AtanDown) = N3.frac (102433943401141698369) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G034082P03AtanDown ^ 2) = (q11EdgeS001G034082P03AtanDown * q11EdgeS001G034082P03AtanDown) := pow_two q11EdgeS001G034082P03AtanDown
  have hBridge8 : (q11EdgeS001G034082P03AtanDown ^ 2) = N3.frac (102433943401141698369) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G034082P03AtanDown ^ 2)) = N3.frac (-102433943401141698369) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (102433943401141698369) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G034082P03AtanH3 = N3.frac (3908450267122278954321330644385793574722725255) (((77 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_1e1bd75404a139e2
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G034082P03AtanH4 = N3.frac (206862219755654114117303) (((99 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_ef05dcfdba68100f
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-102433943401141698369 : Int) * (206862219755654114117303 : Int) * (((11 * 2 ^ 148 : Nat) : Int) : Int) = (-2354412545587245512707967371474007189975423 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((99 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G034082P03AtanDown ^ 2)) * q11EdgeS001G034082P03AtanH4) = N3.frac (-2354412545587245512707967371474007189975423) (((11 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 148 : Nat) : Int) + (-2354412545587245512707967371474007189975423 : Int) * 7) * (((77 * 2 ^ 148 : Nat) : Int) : Int) = (3908450267122278954321330644385793574722725255 : Int) * 7 * ((11 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G034082P03AtanDown ^ 2)) * q11EdgeS001G034082P03AtanH4)) = N3.frac (3908450267122278954321330644385793574722725255) (((77 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (3908450267122278954321330644385793574722725255 : Int) * ((77 * 2 ^ 148 : Nat) : Int) = (3908450267122278954321330644385793574722725255 : Int) * ((77 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G034082P03AtanDown ^ 2)) * q11EdgeS001G034082P03AtanH4)) = q11EdgeS001G034082P03AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G034082P03AtanDown ^ 2) 3 2 q11EdgeS001G034082P03AtanH4 q11EdgeS001G034082P03AtanH3 q11EdgeS001G034082P03AtanH4_exact hBridge33
private theorem root158SharedFracBridge_f293927da7c96290 : q11EdgeS001G034082P03AtanH2 = N3.frac (516977183475406912674433772980900832490035848688928759350990154251933) (((385 * 2 ^ 222 : Nat) : Int)) := by simp only [q11EdgeS001G034082P03AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G034082P03AtanH2_exact : hsum (-q11EdgeS001G034082P03AtanDown ^ 2) 2 4 = q11EdgeS001G034082P03AtanH2 := by
  have hBridge1 : q11EdgeS001G034082P03AtanDown = N3.frac (10120965537) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (10120965537 : Int) * (10120965537 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (102433943401141698369 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS001G034082P03AtanDown * q11EdgeS001G034082P03AtanDown) = N3.frac (102433943401141698369) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G034082P03AtanDown ^ 2) = (q11EdgeS001G034082P03AtanDown * q11EdgeS001G034082P03AtanDown) := pow_two q11EdgeS001G034082P03AtanDown
  have hBridge8 : (q11EdgeS001G034082P03AtanDown ^ 2) = N3.frac (102433943401141698369) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G034082P03AtanDown ^ 2)) = N3.frac (-102433943401141698369) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (102433943401141698369) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G034082P03AtanH2 = N3.frac (516977183475406912674433772980900832490035848688928759350990154251933) (((385 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_f293927da7c96290
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G034082P03AtanH3 = N3.frac (3908450267122278954321330644385793574722725255) (((77 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_1e1bd75404a139e2
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-102433943401141698369 : Int) * (3908450267122278954321330644385793574722725255 : Int) * (((77 * 2 ^ 222 : Nat) : Int) : Int) = (-400357973448580674581253488845411595495836288995452182050868609095 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((77 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G034082P03AtanDown ^ 2)) * q11EdgeS001G034082P03AtanH3) = N3.frac (-400357973448580674581253488845411595495836288995452182050868609095) (((77 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 222 : Nat) : Int) + (-400357973448580674581253488845411595495836288995452182050868609095 : Int) * 5) * (((385 * 2 ^ 222 : Nat) : Int) : Int) = (516977183475406912674433772980900832490035848688928759350990154251933 : Int) * 5 * ((77 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G034082P03AtanDown ^ 2)) * q11EdgeS001G034082P03AtanH3)) = N3.frac (516977183475406912674433772980900832490035848688928759350990154251933) (((385 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (516977183475406912674433772980900832490035848688928759350990154251933 : Int) * ((385 * 2 ^ 222 : Nat) : Int) = (516977183475406912674433772980900832490035848688928759350990154251933 : Int) * ((385 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G034082P03AtanDown ^ 2)) * q11EdgeS001G034082P03AtanH3)) = q11EdgeS001G034082P03AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G034082P03AtanDown ^ 2) 2 3 q11EdgeS001G034082P03AtanH3 q11EdgeS001G034082P03AtanH2 q11EdgeS001G034082P03AtanH3_exact hBridge33
private theorem root158SharedFracBridge_7116b8984c6aaaa7 : q11EdgeS001G034082P03AtanH1 = N3.frac (48857310145893167013858337044693504685432234150775059104294555881747276045894579421574407529) (((1155 * 2 ^ 296 : Nat) : Int)) := by simp only [q11EdgeS001G034082P03AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G034082P03AtanH1_exact : hsum (-q11EdgeS001G034082P03AtanDown ^ 2) 1 5 = q11EdgeS001G034082P03AtanH1 := by
  have hBridge1 : q11EdgeS001G034082P03AtanDown = N3.frac (10120965537) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (10120965537 : Int) * (10120965537 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (102433943401141698369 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS001G034082P03AtanDown * q11EdgeS001G034082P03AtanDown) = N3.frac (102433943401141698369) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G034082P03AtanDown ^ 2) = (q11EdgeS001G034082P03AtanDown * q11EdgeS001G034082P03AtanDown) := pow_two q11EdgeS001G034082P03AtanDown
  have hBridge8 : (q11EdgeS001G034082P03AtanDown ^ 2) = N3.frac (102433943401141698369) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G034082P03AtanDown ^ 2)) = N3.frac (-102433943401141698369) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (102433943401141698369) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G034082P03AtanH1 = N3.frac (48857310145893167013858337044693504685432234150775059104294555881747276045894579421574407529) (((1155 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_7116b8984c6aaaa7
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G034082P03AtanH2 = N3.frac (516977183475406912674433772980900832490035848688928759350990154251933) (((385 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_f293927da7c96290
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-102433943401141698369 : Int) * (516977183475406912674433772980900832490035848688928759350990154251933 : Int) * (((385 * 2 ^ 296 : Nat) : Int) : Int) = (-52956011551801478992045777552385771622908023937177308879191226947507993220236690321197277 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((385 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G034082P03AtanDown ^ 2)) * q11EdgeS001G034082P03AtanH2) = N3.frac (-52956011551801478992045777552385771622908023937177308879191226947507993220236690321197277) (((385 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 296 : Nat) : Int) + (-52956011551801478992045777552385771622908023937177308879191226947507993220236690321197277 : Int) * 3) * (((1155 * 2 ^ 296 : Nat) : Int) : Int) = (48857310145893167013858337044693504685432234150775059104294555881747276045894579421574407529 : Int) * 3 * ((385 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G034082P03AtanDown ^ 2)) * q11EdgeS001G034082P03AtanH2)) = N3.frac (48857310145893167013858337044693504685432234150775059104294555881747276045894579421574407529) (((1155 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (48857310145893167013858337044693504685432234150775059104294555881747276045894579421574407529 : Int) * ((1155 * 2 ^ 296 : Nat) : Int) = (48857310145893167013858337044693504685432234150775059104294555881747276045894579421574407529 : Int) * ((1155 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G034082P03AtanDown ^ 2)) * q11EdgeS001G034082P03AtanH2)) = q11EdgeS001G034082P03AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G034082P03AtanDown ^ 2) 1 4 q11EdgeS001G034082P03AtanH2 q11EdgeS001G034082P03AtanH1 q11EdgeS001G034082P03AtanH2_exact hBridge33
private theorem root158SharedFracBridge_c415dcbb3787f103 : q11EdgeS001G034082P03AtanH0 = N3.frac (924221212185350529521931628713800821541557028370969262057572082877129989640204862293539310386482656042280711398173) (((385 * 2 ^ 370 : Nat) : Int)) := by simp only [q11EdgeS001G034082P03AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G034082P03AtanH0_exact : hsum (-q11EdgeS001G034082P03AtanDown ^ 2) 0 6 = q11EdgeS001G034082P03AtanH0 := by
  have hBridge1 : q11EdgeS001G034082P03AtanDown = N3.frac (10120965537) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (10120965537 : Int) * (10120965537 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (102433943401141698369 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS001G034082P03AtanDown * q11EdgeS001G034082P03AtanDown) = N3.frac (102433943401141698369) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G034082P03AtanDown ^ 2) = (q11EdgeS001G034082P03AtanDown * q11EdgeS001G034082P03AtanDown) := pow_two q11EdgeS001G034082P03AtanDown
  have hBridge8 : (q11EdgeS001G034082P03AtanDown ^ 2) = N3.frac (102433943401141698369) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G034082P03AtanDown ^ 2)) = N3.frac (-102433943401141698369) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (102433943401141698369) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G034082P03AtanH0 = N3.frac (924221212185350529521931628713800821541557028370969262057572082877129989640204862293539310386482656042280711398173) (((385 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_c415dcbb3787f103
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G034082P03AtanH1 = N3.frac (48857310145893167013858337044693504685432234150775059104294555881747276045894579421574407529) (((1155 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_7116b8984c6aaaa7
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-102433943401141698369 : Int) * (48857310145893167013858337044693504685432234150775059104294555881747276045894579421574407529 : Int) * (((385 * 2 ^ 370 : Nat) : Int) : Int) = (-1668215647405482241217201764427408131032059710646763770070309739728096420978370457589382736728557441029333540067 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((1155 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G034082P03AtanDown ^ 2)) * q11EdgeS001G034082P03AtanH1) = N3.frac (-1668215647405482241217201764427408131032059710646763770070309739728096420978370457589382736728557441029333540067) (((385 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 370 : Nat) : Int) + (-1668215647405482241217201764427408131032059710646763770070309739728096420978370457589382736728557441029333540067 : Int) * 1) * (((385 * 2 ^ 370 : Nat) : Int) : Int) = (924221212185350529521931628713800821541557028370969262057572082877129989640204862293539310386482656042280711398173 : Int) * 1 * ((385 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G034082P03AtanDown ^ 2)) * q11EdgeS001G034082P03AtanH1)) = N3.frac (924221212185350529521931628713800821541557028370969262057572082877129989640204862293539310386482656042280711398173) (((385 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (924221212185350529521931628713800821541557028370969262057572082877129989640204862293539310386482656042280711398173 : Int) * ((385 * 2 ^ 370 : Nat) : Int) = (924221212185350529521931628713800821541557028370969262057572082877129989640204862293539310386482656042280711398173 : Int) * ((385 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G034082P03AtanDown ^ 2)) * q11EdgeS001G034082P03AtanH1)) = q11EdgeS001G034082P03AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G034082P03AtanDown ^ 2) 0 5 q11EdgeS001G034082P03AtanH1 q11EdgeS001G034082P03AtanH0 q11EdgeS001G034082P03AtanH1_exact hBridge33
theorem q11EdgeS001G034082P03AtanP0_exact : (q11EdgeS001G034082P03AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G034082P03AtanP0 := by
  have hBridge1 : q11EdgeS001G034082P03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G034082P03AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_59c6b36ce2ad32e9 : q11EdgeS001G034082P03AtanP1 = N3.frac (102433943401141698369) (((1 * 2 ^ 74 : Nat) : Int)) := by simp only [q11EdgeS001G034082P03AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G034082P03AtanP1_exact : (q11EdgeS001G034082P03AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G034082P03AtanP1 := by
  have hBridge1 : q11EdgeS001G034082P03AtanP1 = N3.frac (102433943401141698369) (((1 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_59c6b36ce2ad32e9
  have hBridge2 : q11EdgeS001G034082P03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G034082P03AtanDown = N3.frac (10120965537) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (10120965537 : Int) * (10120965537 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (102433943401141698369 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS001G034082P03AtanDown * q11EdgeS001G034082P03AtanDown) = N3.frac (102433943401141698369) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G034082P03AtanDown ^ 2) = (q11EdgeS001G034082P03AtanDown * q11EdgeS001G034082P03AtanDown) := pow_two q11EdgeS001G034082P03AtanDown
  have hBridge10 : (q11EdgeS001G034082P03AtanDown ^ 2) = N3.frac (102433943401141698369) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (102433943401141698369 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (102433943401141698369 : Int) * 1 * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G034082P03AtanP0 * (q11EdgeS001G034082P03AtanDown ^ 2)) = N3.frac (102433943401141698369) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (102433943401141698369 : Int) * ((1 * 2 ^ 74 : Nat) : Int) = (102433943401141698369 : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G034082P03AtanP0 * (q11EdgeS001G034082P03AtanDown ^ 2)) = q11EdgeS001G034082P03AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G034082P03AtanDown ^ 2) 0 q11EdgeS001G034082P03AtanP0 q11EdgeS001G034082P03AtanP1 q11EdgeS001G034082P03AtanP0_exact hBridge19
private theorem root158SharedFracBridge_6ef6355d30d89da8 : q11EdgeS001G034082P03AtanP2 = N3.frac (10492712760708300892221340104365777260161) (((1 * 2 ^ 148 : Nat) : Int)) := by simp only [q11EdgeS001G034082P03AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G034082P03AtanP2_exact : (q11EdgeS001G034082P03AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G034082P03AtanP2 := by
  have hBridge1 : q11EdgeS001G034082P03AtanP2 = N3.frac (10492712760708300892221340104365777260161) (((1 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_6ef6355d30d89da8
  have hBridge2 : q11EdgeS001G034082P03AtanP1 = N3.frac (102433943401141698369) (((1 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_59c6b36ce2ad32e9
  have hBridge3 : q11EdgeS001G034082P03AtanDown = N3.frac (10120965537) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (10120965537 : Int) * (10120965537 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (102433943401141698369 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS001G034082P03AtanDown * q11EdgeS001G034082P03AtanDown) = N3.frac (102433943401141698369) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G034082P03AtanDown ^ 2) = (q11EdgeS001G034082P03AtanDown * q11EdgeS001G034082P03AtanDown) := pow_two q11EdgeS001G034082P03AtanDown
  have hBridge10 : (q11EdgeS001G034082P03AtanDown ^ 2) = N3.frac (102433943401141698369) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (102433943401141698369 : Int) * (102433943401141698369 : Int) * (((1 * 2 ^ 148 : Nat) : Int) : Int) = (10492712760708300892221340104365777260161 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G034082P03AtanP1 * (q11EdgeS001G034082P03AtanDown ^ 2)) = N3.frac (10492712760708300892221340104365777260161) (((1 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (10492712760708300892221340104365777260161 : Int) * ((1 * 2 ^ 148 : Nat) : Int) = (10492712760708300892221340104365777260161 : Int) * ((1 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G034082P03AtanP1 * (q11EdgeS001G034082P03AtanDown ^ 2)) = q11EdgeS001G034082P03AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G034082P03AtanDown ^ 2) 1 q11EdgeS001G034082P03AtanP1 q11EdgeS001G034082P03AtanP2 q11EdgeS001G034082P03AtanP1_exact hBridge19
private theorem root158SharedFracBridge_0405163ca66b77f8 : q11EdgeS001G034082P03AtanP3 = N3.frac (1074809945054831350549256406936164469548487646564743102377409) (((1 * 2 ^ 222 : Nat) : Int)) := by simp only [q11EdgeS001G034082P03AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G034082P03AtanP3_exact : (q11EdgeS001G034082P03AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G034082P03AtanP3 := by
  have hBridge1 : q11EdgeS001G034082P03AtanP3 = N3.frac (1074809945054831350549256406936164469548487646564743102377409) (((1 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_0405163ca66b77f8
  have hBridge2 : q11EdgeS001G034082P03AtanP2 = N3.frac (10492712760708300892221340104365777260161) (((1 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_6ef6355d30d89da8
  have hBridge3 : q11EdgeS001G034082P03AtanDown = N3.frac (10120965537) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (10120965537 : Int) * (10120965537 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (102433943401141698369 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS001G034082P03AtanDown * q11EdgeS001G034082P03AtanDown) = N3.frac (102433943401141698369) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G034082P03AtanDown ^ 2) = (q11EdgeS001G034082P03AtanDown * q11EdgeS001G034082P03AtanDown) := pow_two q11EdgeS001G034082P03AtanDown
  have hBridge10 : (q11EdgeS001G034082P03AtanDown ^ 2) = N3.frac (102433943401141698369) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (10492712760708300892221340104365777260161 : Int) * (102433943401141698369 : Int) * (((1 * 2 ^ 222 : Nat) : Int) : Int) = (1074809945054831350549256406936164469548487646564743102377409 : Int) * ((1 * 2 ^ 148 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G034082P03AtanP2 * (q11EdgeS001G034082P03AtanDown ^ 2)) = N3.frac (1074809945054831350549256406936164469548487646564743102377409) (((1 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1074809945054831350549256406936164469548487646564743102377409 : Int) * ((1 * 2 ^ 222 : Nat) : Int) = (1074809945054831350549256406936164469548487646564743102377409 : Int) * ((1 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G034082P03AtanP2 * (q11EdgeS001G034082P03AtanDown ^ 2)) = q11EdgeS001G034082P03AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G034082P03AtanDown ^ 2) 2 q11EdgeS001G034082P03AtanP2 q11EdgeS001G034082P03AtanP3 q11EdgeS001G034082P03AtanP2_exact hBridge19
private theorem root158SharedFracBridge_95fc803960316d54 : q11EdgeS001G034082P03AtanP4 = N3.frac (110097021078730813219962170268678591980782626405811357896967534597538887877745921) (((1 * 2 ^ 296 : Nat) : Int)) := by simp only [q11EdgeS001G034082P03AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G034082P03AtanP4_exact : (q11EdgeS001G034082P03AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G034082P03AtanP4 := by
  have hBridge1 : q11EdgeS001G034082P03AtanP4 = N3.frac (110097021078730813219962170268678591980782626405811357896967534597538887877745921) (((1 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_95fc803960316d54
  have hBridge2 : q11EdgeS001G034082P03AtanP3 = N3.frac (1074809945054831350549256406936164469548487646564743102377409) (((1 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_0405163ca66b77f8
  have hBridge3 : q11EdgeS001G034082P03AtanDown = N3.frac (10120965537) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (10120965537 : Int) * (10120965537 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (102433943401141698369 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS001G034082P03AtanDown * q11EdgeS001G034082P03AtanDown) = N3.frac (102433943401141698369) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G034082P03AtanDown ^ 2) = (q11EdgeS001G034082P03AtanDown * q11EdgeS001G034082P03AtanDown) := pow_two q11EdgeS001G034082P03AtanDown
  have hBridge10 : (q11EdgeS001G034082P03AtanDown ^ 2) = N3.frac (102433943401141698369) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1074809945054831350549256406936164469548487646564743102377409 : Int) * (102433943401141698369 : Int) * (((1 * 2 ^ 296 : Nat) : Int) : Int) = (110097021078730813219962170268678591980782626405811357896967534597538887877745921 : Int) * ((1 * 2 ^ 222 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G034082P03AtanP3 * (q11EdgeS001G034082P03AtanDown ^ 2)) = N3.frac (110097021078730813219962170268678591980782626405811357896967534597538887877745921) (((1 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (110097021078730813219962170268678591980782626405811357896967534597538887877745921 : Int) * ((1 * 2 ^ 296 : Nat) : Int) = (110097021078730813219962170268678591980782626405811357896967534597538887877745921 : Int) * ((1 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G034082P03AtanP3 * (q11EdgeS001G034082P03AtanDown ^ 2)) = q11EdgeS001G034082P03AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G034082P03AtanDown ^ 2) 3 q11EdgeS001G034082P03AtanP3 q11EdgeS001G034082P03AtanP4 q11EdgeS001G034082P03AtanP3_exact hBridge19
private theorem root158SharedFracBridge_8d05ea3fa2bc26b1 : q11EdgeS001G034082P03AtanP5 = N3.frac (11277672025813016654606922289486260131788632081205902069806166630034483324463933010998967789402102849) (((1 * 2 ^ 370 : Nat) : Int)) := by simp only [q11EdgeS001G034082P03AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G034082P03AtanP5_exact : (q11EdgeS001G034082P03AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G034082P03AtanP5 := by
  have hBridge1 : q11EdgeS001G034082P03AtanP5 = N3.frac (11277672025813016654606922289486260131788632081205902069806166630034483324463933010998967789402102849) (((1 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_8d05ea3fa2bc26b1
  have hBridge2 : q11EdgeS001G034082P03AtanP4 = N3.frac (110097021078730813219962170268678591980782626405811357896967534597538887877745921) (((1 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_95fc803960316d54
  have hBridge3 : q11EdgeS001G034082P03AtanDown = N3.frac (10120965537) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (10120965537 : Int) * (10120965537 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (102433943401141698369 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS001G034082P03AtanDown * q11EdgeS001G034082P03AtanDown) = N3.frac (102433943401141698369) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G034082P03AtanDown ^ 2) = (q11EdgeS001G034082P03AtanDown * q11EdgeS001G034082P03AtanDown) := pow_two q11EdgeS001G034082P03AtanDown
  have hBridge10 : (q11EdgeS001G034082P03AtanDown ^ 2) = N3.frac (102433943401141698369) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (110097021078730813219962170268678591980782626405811357896967534597538887877745921 : Int) * (102433943401141698369 : Int) * (((1 * 2 ^ 370 : Nat) : Int) : Int) = (11277672025813016654606922289486260131788632081205902069806166630034483324463933010998967789402102849 : Int) * ((1 * 2 ^ 296 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G034082P03AtanP4 * (q11EdgeS001G034082P03AtanDown ^ 2)) = N3.frac (11277672025813016654606922289486260131788632081205902069806166630034483324463933010998967789402102849) (((1 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (11277672025813016654606922289486260131788632081205902069806166630034483324463933010998967789402102849 : Int) * ((1 * 2 ^ 370 : Nat) : Int) = (11277672025813016654606922289486260131788632081205902069806166630034483324463933010998967789402102849 : Int) * ((1 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G034082P03AtanP4 * (q11EdgeS001G034082P03AtanDown ^ 2)) = q11EdgeS001G034082P03AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G034082P03AtanDown ^ 2) 4 q11EdgeS001G034082P03AtanP4 q11EdgeS001G034082P03AtanP5 q11EdgeS001G034082P03AtanP4_exact hBridge19
private theorem root158SharedFracBridge_7e626a55274ef7e4 : q11EdgeS001G034082P03AtanP6 = N3.frac (1155216417988769586739250474062968544931329488410042382664321575498192429494034945415358014116020903661288662907873553281) (((1 * 2 ^ 444 : Nat) : Int)) := by simp only [q11EdgeS001G034082P03AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G034082P03AtanP6_exact : (q11EdgeS001G034082P03AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G034082P03AtanP6 := by
  have hBridge1 : q11EdgeS001G034082P03AtanP6 = N3.frac (1155216417988769586739250474062968544931329488410042382664321575498192429494034945415358014116020903661288662907873553281) (((1 * 2 ^ 444 : Nat) : Int)) := root158SharedFracBridge_7e626a55274ef7e4
  have hBridge2 : q11EdgeS001G034082P03AtanP5 = N3.frac (11277672025813016654606922289486260131788632081205902069806166630034483324463933010998967789402102849) (((1 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_8d05ea3fa2bc26b1
  have hBridge3 : q11EdgeS001G034082P03AtanDown = N3.frac (10120965537) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (10120965537 : Int) * (10120965537 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (102433943401141698369 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS001G034082P03AtanDown * q11EdgeS001G034082P03AtanDown) = N3.frac (102433943401141698369) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G034082P03AtanDown ^ 2) = (q11EdgeS001G034082P03AtanDown * q11EdgeS001G034082P03AtanDown) := pow_two q11EdgeS001G034082P03AtanDown
  have hBridge10 : (q11EdgeS001G034082P03AtanDown ^ 2) = N3.frac (102433943401141698369) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (11277672025813016654606922289486260131788632081205902069806166630034483324463933010998967789402102849 : Int) * (102433943401141698369 : Int) * (((1 * 2 ^ 444 : Nat) : Int) : Int) = (1155216417988769586739250474062968544931329488410042382664321575498192429494034945415358014116020903661288662907873553281 : Int) * ((1 * 2 ^ 370 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G034082P03AtanP5 * (q11EdgeS001G034082P03AtanDown ^ 2)) = N3.frac (1155216417988769586739250474062968544931329488410042382664321575498192429494034945415358014116020903661288662907873553281) (((1 * 2 ^ 444 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1155216417988769586739250474062968544931329488410042382664321575498192429494034945415358014116020903661288662907873553281 : Int) * ((1 * 2 ^ 444 : Nat) : Int) = (1155216417988769586739250474062968544931329488410042382664321575498192429494034945415358014116020903661288662907873553281 : Int) * ((1 * 2 ^ 444 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G034082P03AtanP5 * (q11EdgeS001G034082P03AtanDown ^ 2)) = q11EdgeS001G034082P03AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G034082P03AtanDown ^ 2) 5 q11EdgeS001G034082P03AtanP5 q11EdgeS001G034082P03AtanP6 q11EdgeS001G034082P03AtanP5_exact hBridge19
def q11EdgeS001G034082P03AtanSeries : QI := ⟨((2296999546501779976334554530594967005045368389850910724635251101102676814795181101908404337911264266727491196957202590960691053652703765774721975647 : Rat) / (5005 * 2 ^ 481)), ((2296999546530209508907296237412569173950654157858321626469524829401659605734557246939398095538696343320166859081655450421688361537605797111609064097 : Rat) / (5005 * 2 ^ 481))⟩
def q11EdgeS001G034082P03AtanShifted : QI := ⟨((2296999546501779976334554530594967005045368389850910724635251101102676814795181101908404337911264266727491196957202590960691053652703765774721975647 : Rat) / (5005 * 2 ^ 481)), ((2296999546530209508907296237412569173950654157858321626469524829401659605734557246939398095538696343320166859081655450421688361537605797111609064097 : Rat) / (5005 * 2 ^ 481))⟩
def q11EdgeS001G034082P03AtanPositive : QI := ⟨((892416922095612870797193922493610585118279183755909503487668533581948236595881222363806313250480425303357961658955513642714895772680055478876262927509370627921571 : Rat) / (95462799072265625 * 2 ^ 481)), ((892416922096155121101015204341772617819503219197471371686768857551586385800895965231471482263606061325538461357265996289991710153087931165765992611056359662184797 : Rat) / (95462799072265625 * 2 ^ 481))⟩
def q11EdgeS001G034082P03AtanValue : QI := ⟨((823143492493 : Rat) / 549755813888), ((411571746247 : Rat) / 274877906944)⟩
private theorem root158SharedFracBridge_5b5cc2ef116c48b5 : q11EdgeS001G034082P03AtanSeries.lo = N3.frac (2296999546501779976334554530594967005045368389850910724635251101102676814795181101908404337911264266727491196957202590960691053652703765774721975647) (((5005 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS001G034082P03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_65bb56f773f7dcac : q11EdgeS001G034082P03AtanSeries.hi = N3.frac (2296999546530209508907296237412569173950654157858321626469524829401659605734557246939398095538696343320166859081655450421688361537605797111609064097) (((5005 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS001G034082P03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G034082P03AtanSeries_exact : atser q11EdgeS001G034082P03AtanRatio = q11EdgeS001G034082P03AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G034082P03AtanRatio q11EdgeS001G034082P03AtanDown q11EdgeS001G034082P03AtanUp q11EdgeS001G034082P03AtanH0 q11EdgeS001G034082P03AtanP6 q11EdgeS001G034082P03AtanSeries
    q11EdgeS001G034082P03AtanDown_exact q11EdgeS001G034082P03AtanUp_exact q11EdgeS001G034082P03AtanH0_exact q11EdgeS001G034082P03AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G034082P03AtanDown = N3.frac (10120965537) (137438953472) := rfl
  have hBridge5 : q11EdgeS001G034082P03AtanUp = N3.frac (80967724297) (1099511627776) := rfl
  have hBridge6 : q11EdgeS001G034082P03AtanH0 = N3.frac (924221212185350529521931628713800821541557028370969262057572082877129989640204862293539310386482656042280711398173) (((385 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_c415dcbb3787f103
  have hBridge7 : q11EdgeS001G034082P03AtanP6 = N3.frac (1155216417988769586739250474062968544931329488410042382664321575498192429494034945415358014116020903661288662907873553281) (((1 * 2 ^ 444 : Nat) : Int)) := root158SharedFracBridge_7e626a55274ef7e4
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (137438953472 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 137438953471 rfl
  have hInt10 : (0 : Int) * 137438953472 ≤ (10120965537 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10120965537 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS001G034082P03AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (10120965537 : Int) * (924221212185350529521931628713800821541557028370969262057572082877129989640204862293539310386482656042280711398173 : Int) * (((385 * 2 ^ 407 : Nat) : Int) : Int) = (9354011037092297165556171099882657751104385897462711152571008760692740430617680440892742138176337112452147894940752017763901 : Int) * 137438953472 * ((385 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G034082P03AtanDown * q11EdgeS001G034082P03AtanH0) = N3.frac (9354011037092297165556171099882657751104385897462711152571008760692740430617680440892742138176337112452147894940752017763901) (((385 * 2 ^ 407 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (10120965537 : Int) * (1155216417988769586739250474062968544931329488410042382664321575498192429494034945415358014116020903661288662907873553281 : Int) * (((1 * 2 ^ 481 : Nat) : Int) : Int) = (11691905554240923840421686253202217011165021783789879879654964905102749184703430029622514611385007085527499678299398438710734276897 : Int) * 137438953472 * ((1 * 2 ^ 444 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS001G034082P03AtanDown * q11EdgeS001G034082P03AtanP6) = N3.frac (11691905554240923840421686253202217011165021783789879879654964905102749184703430029622514611385007085527499678299398438710734276897) (((1 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11691905554240923840421686253202217011165021783789879879654964905102749184703430029622514611385007085527499678299398438710734276897 : Int) * 1 * (((13 * 2 ^ 481 : Nat) : Int) : Int) = (11691905554240923840421686253202217011165021783789879879654964905102749184703430029622514611385007085527499678299398438710734276897 : Int) * ((1 * 2 ^ 481 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS001G034082P03AtanDown * q11EdgeS001G034082P03AtanP6) / (13 : Rat)) = N3.frac (11691905554240923840421686253202217011165021783789879879654964905102749184703430029622514611385007085527499678299398438710734276897) (((13 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((385 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt30 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : ((9354011037092297165556171099882657751104385897462711152571008760692740430617680440892742138176337112452147894940752017763901 : Int) * ((13 * 2 ^ 481 : Nat) : Int) - (11691905554240923840421686253202217011165021783789879879654964905102749184703430029622514611385007085527499678299398438710734276897 : Int) * ((385 * 2 ^ 407 : Nat) : Int)) * (((5005 * 2 ^ 481 : Nat) : Int) : Int) = (2296999546501779976334554530594967005045368389850910724635251101102676814795181101908404337911264266727491196957202590960691053652703765774721975647 : Int) * ((385 * 2 ^ 407 : Nat) : Int) * ((13 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS001G034082P03AtanDown * q11EdgeS001G034082P03AtanH0) - ((q11EdgeS001G034082P03AtanDown * q11EdgeS001G034082P03AtanP6) / (13 : Rat))) = N3.frac (2296999546501779976334554530594967005045368389850910724635251101102676814795181101908404337911264266727491196957202590960691053652703765774721975647) (((5005 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((385 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt35 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt37 : ((9354011037092297165556171099882657751104385897462711152571008760692740430617680440892742138176337112452147894940752017763901 : Int) * ((13 * 2 ^ 481 : Nat) : Int) + (11691905554240923840421686253202217011165021783789879879654964905102749184703430029622514611385007085527499678299398438710734276897 : Int) * ((385 * 2 ^ 407 : Nat) : Int)) * (((5005 * 2 ^ 481 : Nat) : Int) : Int) = (2296999546501788979101831296106324129743783355558009321702024619310184149118158031025276559552387076063741963412658447135443344189501573040115186337 : Int) * ((385 * 2 ^ 407 : Nat) : Int) * ((13 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS001G034082P03AtanDown * q11EdgeS001G034082P03AtanH0) + ((q11EdgeS001G034082P03AtanDown * q11EdgeS001G034082P03AtanP6) / (13 : Rat))) = N3.frac (2296999546501788979101831296106324129743783355558009321702024619310184149118158031025276559552387076063741963412658447135443344189501573040115186337) (((5005 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((80967724297 : Int) * 137438953472 - (10120965537 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 137438953472 := rfl
  have hBridge43 : (q11EdgeS001G034082P03AtanUp - q11EdgeS001G034082P03AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt47 : ((2296999546501788979101831296106324129743783355558009321702024619310184149118158031025276559552387076063741963412658447135443344189501573040115186337 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 481 : Nat) : Int)) * (((5005 * 2 ^ 481 : Nat) : Int) : Int) = (2296999546530209508907296237412569173950654157858321626469524829401659605734557246939398095538696343320166859081655450421688361537605797111609064097 : Int) * ((5005 * 2 ^ 481 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS001G034082P03AtanDown * q11EdgeS001G034082P03AtanH0) + ((q11EdgeS001G034082P03AtanDown * q11EdgeS001G034082P03AtanP6) / (13 : Rat))) + (q11EdgeS001G034082P03AtanUp - q11EdgeS001G034082P03AtanDown)) = N3.frac (2296999546530209508907296237412569173950654157858321626469524829401659605734557246939398095538696343320166859081655450421688361537605797111609064097) (((5005 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS001G034082P03AtanSeries.lo = N3.frac (2296999546501779976334554530594967005045368389850910724635251101102676814795181101908404337911264266727491196957202590960691053652703765774721975647) (((5005 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_5b5cc2ef116c48b5
  have hBridge52 : q11EdgeS001G034082P03AtanSeries.hi = N3.frac (2296999546530209508907296237412569173950654157858321626469524829401659605734557246939398095538696343320166859081655450421688361537605797111609064097) (((5005 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_65bb56f773f7dcac
  have hInt53 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt54 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (2296999546501779976334554530594967005045368389850910724635251101102676814795181101908404337911264266727491196957202590960691053652703765774721975647 : Int) * ((5005 * 2 ^ 481 : Nat) : Int) = (2296999546501779976334554530594967005045368389850910724635251101102676814795181101908404337911264266727491196957202590960691053652703765774721975647 : Int) * ((5005 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS001G034082P03AtanDown * q11EdgeS001G034082P03AtanH0) - ((q11EdgeS001G034082P03AtanDown * q11EdgeS001G034082P03AtanP6) / (13 : Rat))) = q11EdgeS001G034082P03AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt58 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (2296999546530209508907296237412569173950654157858321626469524829401659605734557246939398095538696343320166859081655450421688361537605797111609064097 : Int) * ((5005 * 2 ^ 481 : Nat) : Int) = (2296999546530209508907296237412569173950654157858321626469524829401659605734557246939398095538696343320166859081655450421688361537605797111609064097 : Int) * ((5005 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS001G034082P03AtanDown * q11EdgeS001G034082P03AtanH0) + ((q11EdgeS001G034082P03AtanDown * q11EdgeS001G034082P03AtanP6) / (13 : Rat))) + (q11EdgeS001G034082P03AtanUp - q11EdgeS001G034082P03AtanDown)) = q11EdgeS001G034082P03AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_ea29ffd2f4e70f3a : q11EdgeS001G034082P03AtanShifted.lo = N3.frac (2296999546501779976334554530594967005045368389850910724635251101102676814795181101908404337911264266727491196957202590960691053652703765774721975647) (((5005 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS001G034082P03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_d31b3fb62baf6f05 : q11EdgeS001G034082P03AtanShifted.hi = N3.frac (2296999546530209508907296237412569173950654157858321626469524829401659605734557246939398095538696343320166859081655450421688361537605797111609064097) (((5005 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS001G034082P03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G034082P03AtanShifted_exact : atanS q11EdgeS001G034082P03AtanReduced = q11EdgeS001G034082P03AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G034082P03AtanReduced q11EdgeS001G034082P03AtanRatio q11EdgeS001G034082P03AtanIndex q11EdgeS001G034082P03AtanSeries q11EdgeS001G034082P03AtanShifted
    q11EdgeS001G034082P03AtanIndex_exact q11EdgeS001G034082P03AtanRatio_exact q11EdgeS001G034082P03AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G034082P03AtanSeries.lo = N3.frac (2296999546501779976334554530594967005045368389850910724635251101102676814795181101908404337911264266727491196957202590960691053652703765774721975647) (((5005 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_5b5cc2ef116c48b5
  have hBridge5 : q11EdgeS001G034082P03AtanSeries.hi = N3.frac (2296999546530209508907296237412569173950654157858321626469524829401659605734557246939398095538696343320166859081655450421688361537605797111609064097) (((5005 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_65bb56f773f7dcac
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt8 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt9 : ((0 : Int) * ((5005 * 2 ^ 481 : Nat) : Int) + (2296999546501779976334554530594967005045368389850910724635251101102676814795181101908404337911264266727491196957202590960691053652703765774721975647 : Int) * 1) * (((5005 * 2 ^ 481 : Nat) : Int) : Int) = (2296999546501779976334554530594967005045368389850910724635251101102676814795181101908404337911264266727491196957202590960691053652703765774721975647 : Int) * 1 * ((5005 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS001G034082P03AtanSeries.lo) = N3.frac (2296999546501779976334554530594967005045368389850910724635251101102676814795181101908404337911264266727491196957202590960691053652703765774721975647) (((5005 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt13 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt14 : ((0 : Int) * ((5005 * 2 ^ 481 : Nat) : Int) + (2296999546530209508907296237412569173950654157858321626469524829401659605734557246939398095538696343320166859081655450421688361537605797111609064097 : Int) * 1) * (((5005 * 2 ^ 481 : Nat) : Int) : Int) = (2296999546530209508907296237412569173950654157858321626469524829401659605734557246939398095538696343320166859081655450421688361537605797111609064097 : Int) * 1 * ((5005 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS001G034082P03AtanSeries.hi) = N3.frac (2296999546530209508907296237412569173950654157858321626469524829401659605734557246939398095538696343320166859081655450421688361537605797111609064097) (((5005 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS001G034082P03AtanShifted.lo = N3.frac (2296999546501779976334554530594967005045368389850910724635251101102676814795181101908404337911264266727491196957202590960691053652703765774721975647) (((5005 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_ea29ffd2f4e70f3a
  have hBridge17 : q11EdgeS001G034082P03AtanShifted.hi = N3.frac (2296999546530209508907296237412569173950654157858321626469524829401659605734557246939398095538696343320166859081655450421688361537605797111609064097) (((5005 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_d31b3fb62baf6f05
  have hInt18 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt19 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt20 : (2296999546501779976334554530594967005045368389850910724635251101102676814795181101908404337911264266727491196957202590960691053652703765774721975647 : Int) * ((5005 * 2 ^ 481 : Nat) : Int) = (2296999546501779976334554530594967005045368389850910724635251101102676814795181101908404337911264266727491196957202590960691053652703765774721975647 : Int) * ((5005 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS001G034082P03AtanSeries.lo) = q11EdgeS001G034082P03AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt23 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt24 : (2296999546530209508907296237412569173950654157858321626469524829401659605734557246939398095538696343320166859081655450421688361537605797111609064097 : Int) * ((5005 * 2 ^ 481 : Nat) : Int) = (2296999546530209508907296237412569173950654157858321626469524829401659605734557246939398095538696343320166859081655450421688361537605797111609064097 : Int) * ((5005 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS001G034082P03AtanSeries.hi) = q11EdgeS001G034082P03AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS001G034082P03AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_7e7df7be1e9c64ce : q11EdgeS001G034082P03AtanPositive.lo = N3.frac (892416922095612870797193922493610585118279183755909503487668533581948236595881222363806313250480425303357961658955513642714895772680055478876262927509370627921571) (((95462799072265625 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS001G034082P03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_585f5f5d20d3d3f6 : q11EdgeS001G034082P03AtanPositive.hi = N3.frac (892416922096155121101015204341772617819503219197471371686768857551586385800895965231471482263606061325538461357265996289991710153087931165765992611056359662184797) (((95462799072265625 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS001G034082P03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G034082P03AtanPositive_exact : atanP q11EdgeS001G034082P03AtanMagnitude = q11EdgeS001G034082P03AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G034082P03AtanMagnitude q11EdgeS001G034082P03AtanReduced q11EdgeS001G034082P03AtanShifted q11EdgeS001G034082P03AtanPositive
    q11EdgeS001G034082P03AtanReduced_exact q11EdgeS001G034082P03AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G034082P03AtanMagnitude = N3.frac (29647723311642777317) (2183249932500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (2183249932500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2183249932499999999 rfl
  have hInt7 : (1 : Int) * 2183249932500000000 < (29647723311642777317 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 27464473379142777316 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G034082P03AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS001G034082P03AtanShifted.lo = N3.frac (2296999546501779976334554530594967005045368389850910724635251101102676814795181101908404337911264266727491196957202590960691053652703765774721975647) (((5005 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_ea29ffd2f4e70f3a
  have hBridge24 : q11EdgeS001G034082P03AtanShifted.hi = N3.frac (2296999546530209508907296237412569173950654157858321626469524829401659605734557246939398095538696343320166859081655450421688361537605797111609064097) (((5005 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_d31b3fb62baf6f05
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : (((95462799072265625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt33 : ((157079632679489661923 : Int) * ((5005 * 2 ^ 481 : Nat) : Int) - (2296999546530209508907296237412569173950654157858321626469524829401659605734557246939398095538696343320166859081655450421688361537605797111609064097 : Int) * 100000000000000000000) * (((95462799072265625 * 2 ^ 481 : Nat) : Int) : Int) = (892416922095612870797193922493610585118279183755909503487668533581948236595881222363806313250480425303357961658955513642714895772680055478876262927509370627921571 : Int) * 100000000000000000000 * ((5005 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G034082P03AtanShifted.hi) = N3.frac (892416922095612870797193922493610585118279183755909503487668533581948236595881222363806313250480425303357961658955513642714895772680055478876262927509370627921571) (((95462799072265625 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt42 : (((95462799072265625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt43 : ((314159265358979323847 : Int) * ((5005 * 2 ^ 481 : Nat) : Int) - (2296999546501779976334554530594967005045368389850910724635251101102676814795181101908404337911264266727491196957202590960691053652703765774721975647 : Int) * 200000000000000000000) * (((95462799072265625 * 2 ^ 481 : Nat) : Int) : Int) = (892416922096155121101015204341772617819503219197471371686768857551586385800895965231471482263606061325538461357265996289991710153087931165765992611056359662184797 : Int) * 200000000000000000000 * ((5005 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G034082P03AtanShifted.lo) = N3.frac (892416922096155121101015204341772617819503219197471371686768857551586385800895965231471482263606061325538461357265996289991710153087931165765992611056359662184797) (((95462799072265625 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G034082P03AtanPositive.lo = N3.frac (892416922095612870797193922493610585118279183755909503487668533581948236595881222363806313250480425303357961658955513642714895772680055478876262927509370627921571) (((95462799072265625 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_7e7df7be1e9c64ce
  have hBridge46 : q11EdgeS001G034082P03AtanPositive.hi = N3.frac (892416922096155121101015204341772617819503219197471371686768857551586385800895965231471482263606061325538461357265996289991710153087931165765992611056359662184797) (((95462799072265625 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_585f5f5d20d3d3f6
  have hInt47 : (((95462799072265625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt48 : (((95462799072265625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt49 : (892416922095612870797193922493610585118279183755909503487668533581948236595881222363806313250480425303357961658955513642714895772680055478876262927509370627921571 : Int) * ((95462799072265625 * 2 ^ 481 : Nat) : Int) = (892416922095612870797193922493610585118279183755909503487668533581948236595881222363806313250480425303357961658955513642714895772680055478876262927509370627921571 : Int) * ((95462799072265625 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G034082P03AtanShifted.hi) = q11EdgeS001G034082P03AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((95462799072265625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt52 : (((95462799072265625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt53 : (892416922096155121101015204341772617819503219197471371686768857551586385800895965231471482263606061325538461357265996289991710153087931165765992611056359662184797 : Int) * ((95462799072265625 * 2 ^ 481 : Nat) : Int) = (892416922096155121101015204341772617819503219197471371686768857551586385800895965231471482263606061325538461357265996289991710153087931165765992611056359662184797 : Int) * ((95462799072265625 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G034082P03AtanShifted.lo) = q11EdgeS001G034082P03AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G034082P03AtanValue_exact : atanI q11EdgeS001G034082P03AtanArgument = q11EdgeS001G034082P03AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G034082P03AtanArgument q11EdgeS001G034082P03AtanMagnitude q11EdgeS001G034082P03AtanPositive q11EdgeS001G034082P03AtanValue
    q11EdgeS001G034082P03AtanMagnitude_exact q11EdgeS001G034082P03AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G034082P03AtanArgument = N3.frac (29647723311642777317) (2183249932500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (2183249932500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2183249932499999999 rfl
  have hInt7 : (0 : Int) * 2183249932500000000 ≤ (29647723311642777317 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 29647723311642777317 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G034082P03AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G034082P03AtanPositive.lo = N3.frac (892416922095612870797193922493610585118279183755909503487668533581948236595881222363806313250480425303357961658955513642714895772680055478876262927509370627921571) (((95462799072265625 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_7e7df7be1e9c64ce
  have hBridge10 : q11EdgeS001G034082P03AtanPositive.hi = N3.frac (892416922096155121101015204341772617819503219197471371686768857551586385800895965231471482263606061325538461357265996289991710153087931165765992611056359662184797) (((95462799072265625 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_585f5f5d20d3d3f6
  have hInt11 : 0 < ((95462799072265625 * 2 ^ 481) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt12 : (1646286984986 : Int) * ((95462799072265625 * 2 ^ 481 : Nat) : Int) ≤ (892416922095612870797193922493610585118279183755909503487668533581948236595881222363806313250480425303357961658955513642714895772680055478876262927509370627921571 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 479005276232784877178414388912442623491384747492906740885485012271791895114312755522400291536406848599035444365150554655382909178211255741123988599329765873156096 rfl
  have hInt13 : (892416922095612870797193922493610585118279183755909503487668533581948236595881222363806313250480425303357961658955513642714895772680055478876262927509370627921571 : Int) * 1099511627776 < ((1646286984986 : Int)+1) * ((95462799072265625 * 2 ^ 481 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 117016432993119248724329680572832544365660758184819265052094355668156589413005318845204232917052979421248589992402551560731788021604031580271211400670234126843903 rfl
  have hBridge14 : (rdn q11EdgeS001G034082P03AtanPositive.lo) = N3.frac (1646286984986) 1099511627776 := root129_rdn_cert (1646286984986 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((95462799072265625 * 2 ^ 481) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt16 : ((1646286984988 : Int)-1) * ((95462799072265625 * 2 ^ 481 : Nat) : Int) < (892416922096155121101015204341772617819503219197471371686768857551586385800895965231471482263606061325538461357265996289991710153087931165765992611056359662184797 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 479194081223448909139188568550948931641543869219547601533697078445563683091610819314719339425929884753187102559129281505336491280776755393104067045711621990121471 rfl
  have hInt17 : (892416922096155121101015204341772617819503219197471371686768857551586385800895965231471482263606061325538461357265996289991710153087931165765992611056359662184797 : Int) * 1099511627776 ≤ (1646286984988 : Int) * ((95462799072265625 * 2 ^ 481 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 116827628002455216763555500934326236215501636458178404403882289494384801435707255052885185027529943267096931798423824710778205919038531928291132954288378009878528 rfl
  have hBridge18 : (rup q11EdgeS001G034082P03AtanPositive.hi) = N3.frac (1646286984988) 1099511627776 := root129_rup_cert (1646286984988 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G034082P03AtanValue.lo = N3.frac (823143492493) (549755813888) := rfl
  have hBridge20 : q11EdgeS001G034082P03AtanValue.hi = N3.frac (411571746247) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1646286984986 : Int) * 549755813888 = (823143492493 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G034082P03AtanPositive.lo) = q11EdgeS001G034082P03AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1646286984988 : Int) * 274877906944 = (411571746247 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G034082P03AtanPositive.hi) = q11EdgeS001G034082P03AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G034082P03 : EV := ⟨⟨((-612783388555 : Rat) / 1099511627776), ((-153195847137 : Rat) / 274877906944)⟩, ⟨((316336010697 : Rat) / 549755813888), ((632672021397 : Rat) / 1099511627776)⟩, ⟨((823143492493 : Rat) / 549755813888), ((411571746247 : Rat) / 274877906944)⟩⟩
theorem q11EdgeS001G034082P03AtU_exact : edge q11EdgeS001G034082P03U q11EdgeS001G034082Y = q11EdgeS001G034082P03 := by
  refine q11Edge082_exact q11EdgeS001G034082P03U q11EdgeS001G034082Y q11EdgeS001G034082P03LogArgument q11EdgeS001G034082P03AtanArgument q11EdgeS001G034082P03LogValue q11EdgeS001G034082P03AtanValue q11EdgeS001G034082P03
    q11EdgeS001G034082P03LogArgument_exact q11EdgeS001G034082P03AtanArgument_exact q11EdgeS001G034082P03LogValue_exact q11EdgeS001G034082P03AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G034082P03U = N3.frac (88943169934928331951) (50163609475066651250) := rfl
  have hBridge5 : q11EdgeS001G034082Y = N3.frac (5239799838000000) (40130887580053321) := rfl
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
  have hInt17 : 0 < (50163609475066651250 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 50163609475066651249 rfl
  have hInt18 : (0 : Int) * 50163609475066651250 ≤ (88943169934928331951 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 88943169934928331951 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G034082P03U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (40130887580053321 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 40130887580053320 rfl
  have hInt22 : (0 : Int) * 40130887580053321 ≤ (5239799838000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5239799838000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G034082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G034082P03LogValue.lo = N3.frac (316336010697) (274877906944) := rfl
  have hBridge25 : q11EdgeS001G034082P03LogValue.hi = N3.frac (632672021397) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (316336010697 : Int) * (549755813888 : Int) = (316336010697 : Int) * 2 * 274877906944 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G034082P03LogValue.lo) = N3.frac (316336010697) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (632672021397 : Int) * (1099511627776 : Int) = (632672021397 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G034082P03LogValue.hi) = N3.frac (632672021397) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G034082P03AtanValue.lo = N3.frac (823143492493) (549755813888) := rfl
  have hBridge37 : q11EdgeS001G034082P03AtanValue.hi = N3.frac (411571746247) (274877906944) := rfl
  have hInt38 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((316336010697 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-233419803191 : Int) * 549755813888 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G034082P03LogValue.lo) - (1 : Rat)) = N3.frac (-233419803191) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (50163609475066651250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (27577735954525055300990402560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (88943169934928331951 : Int) * (-233419803191 : Int) * (27577735954525055300990402560000 : Int) = (-20761097221394639520692337055641 : Int) * 50163609475066651250 * 549755813888 := rfl
  have hBridge47 : (q11EdgeS001G034082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G034082P03LogValue.lo) - (1 : Rat))) = N3.frac (-20761097221394639520692337055641) (27577735954525055300990402560000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (40130887580053321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (172360849715781595631190016 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (5239799838000000 : Int) * (823143492493 : Int) * (172360849715781595631190016 : Int) = (33696149520434184501046875 : Int) * 40130887580053321 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS001G034082Y * q11EdgeS001G034082P03AtanValue.lo) = N3.frac (33696149520434184501046875) (172360849715781595631190016) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (27577735954525055300990402560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (172360849715781595631190016 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (27577735954525055300990402560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-20761097221394639520692337055641 : Int) * 172360849715781595631190016 + (33696149520434184501046875 : Int) * 27577735954525055300990402560000) * (27577735954525055300990402560000 : Int) = (-15369713298125170000524837055641 : Int) * 27577735954525055300990402560000 * 172360849715781595631190016 := rfl
  have hBridge57 : ((q11EdgeS001G034082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G034082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS001G034082Y * q11EdgeS001G034082P03AtanValue.lo)) = N3.frac (-15369713298125170000524837055641) (27577735954525055300990402560000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((632672021397 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-466839606379 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G034082P03LogValue.hi) - (1 : Rat)) = N3.frac (-466839606379) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (50163609475066651250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (55155471909050110601980805120000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (88943169934928331951 : Int) * (-466839606379 : Int) * (55155471909050110601980805120000 : Int) = (-41522194442522449531579889115429 : Int) * 50163609475066651250 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS001G034082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G034082P03LogValue.hi) - (1 : Rat))) = N3.frac (-41522194442522449531579889115429) (55155471909050110601980805120000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (40130887580053321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (86180424857890797815595008 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (5239799838000000 : Int) * (411571746247 : Int) * (86180424857890797815595008 : Int) = (16848074760237560218640625 : Int) * 40130887580053321 * 274877906944 := rfl
  have hBridge72 : (q11EdgeS001G034082Y * q11EdgeS001G034082P03AtanValue.hi) = N3.frac (16848074760237560218640625) (86180424857890797815595008) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (55155471909050110601980805120000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (86180424857890797815595008 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (55155471909050110601980805120000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-41522194442522449531579889115429 : Int) * 86180424857890797815595008 + (16848074760237560218640625 : Int) * 55155471909050110601980805120000) * (55155471909050110601980805120000 : Int) = (-30739426595970410991649889115429 : Int) * 55155471909050110601980805120000 * 86180424857890797815595008 := rfl
  have hBridge77 : ((q11EdgeS001G034082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G034082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS001G034082Y * q11EdgeS001G034082P03AtanValue.hi)) = N3.frac (-30739426595970410991649889115429) (55155471909050110601980805120000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (27577735954525055300990402560000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-612783388555 : Int) * 27577735954525055300990402560000 ≤ (-15369713298125170000524837055641 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 16881536715877962885347707715584 rfl
  have hInt80 : (-15369713298125170000524837055641 : Int) * 1099511627776 < ((-612783388555 : Int)+1) * 27577735954525055300990402560000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10696199238647092415642694844415 rfl
  have hBridge81 : (rdn ((q11EdgeS001G034082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G034082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS001G034082Y * q11EdgeS001G034082P03AtanValue.lo))) = N3.frac (-612783388555) 1099511627776 := root129_rdn_cert (-612783388555 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (55155471909050110601980805120000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-612783388548 : Int)-1) * 55155471909050110601980805120000 < (-30739426595970410991649889115429 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10615442764336067693564024324095 rfl
  have hInt84 : (-30739426595970410991649889115429 : Int) * 1099511627776 ≤ (-612783388548 : Int) * 55155471909050110601980805120000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 44540029144714042908416780795904 rfl
  have hBridge85 : (rup ((q11EdgeS001G034082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G034082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS001G034082Y * q11EdgeS001G034082P03AtanValue.hi))) = N3.frac (-612783388548) 1099511627776 := root129_rup_cert (-612783388548 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G034082P03.g.lo = N3.frac (-612783388555) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-612783388555 : Int) * 1099511627776 = (-612783388555 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G034082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G034082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS001G034082Y * q11EdgeS001G034082P03AtanValue.lo))) = q11EdgeS001G034082P03.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G034082P03.g.hi = N3.frac (-153195847137) (274877906944) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-612783388548 : Int) * 274877906944 = (-153195847137 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G034082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G034082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS001G034082Y * q11EdgeS001G034082P03AtanValue.hi))) = q11EdgeS001G034082P03.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G034082P03.l.lo = N3.frac (316336010697) (549755813888) := rfl
  have hInt97 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (316336010697 : Int) * 549755813888 = (316336010697 : Int) * 549755813888 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G034082P03LogValue.lo) = q11EdgeS001G034082P03.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G034082P03.l.hi = N3.frac (632672021397) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (632672021397 : Int) * 1099511627776 = (632672021397 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G034082P03LogValue.hi) = q11EdgeS001G034082P03.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G034082P03.a.lo = N3.frac (823143492493) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (823143492493 : Int) * 549755813888 = (823143492493 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS001G034082P03AtanValue.lo = q11EdgeS001G034082P03.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G034082P03.a.hi = N3.frac (411571746247) (274877906944) := rfl
  have hInt112 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (411571746247 : Int) * 274877906944 = (411571746247 : Int) * 274877906944 := rfl
  have hBridge115 : q11EdgeS001G034082P03AtanValue.hi = q11EdgeS001G034082P03.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G034082P03_exact : edge (q11EdgeS001G034082X - pinnedEdge 3) q11EdgeS001G034082Y = q11EdgeS001G034082P03 := by
  rw [q11EdgeS001G034082P03U_exact]
  exact q11EdgeS001G034082P03AtU_exact

end Li2Lean.P0.Q11Data
end
