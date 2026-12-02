/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S002G030.Coordinates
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
def q11EdgeS002G030082F00U : Rat := ((909038964400807009581 : Rat) / 314755472843930845000)
def q11EdgeS002G030082F00LogArgument : Rat := ((830048065405409718750203137097263825795561 : Rat) / 99071007685206487618886951142414025000000)
def q11EdgeS002G030082F00AtanArgument : Rat := ((129862709200115287083 : Rat) / 8685228612500000000)
theorem q11EdgeS002G030082F00U_exact : q11EdgeS002G030082X + frequencyEdge 0 = q11EdgeS002G030082F00U := by
  have hBridge1 : q11EdgeS002G030082X = N3.frac (751661227978841587081) (314755472843930845000) := rfl
  have hBridge2 : frequencyEdge 0 = N3.frac (1) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, Nat.cast_one, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (314755472843930845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (314755472843930845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((751661227978841587081 : Int) * 2 + (1 : Int) * 314755472843930845000) * (314755472843930845000 : Int) = (909038964400807009581 : Int) * 314755472843930845000 * 2 := rfl
  have hBridge7 : (q11EdgeS002G030082X + frequencyEdge 0) = N3.frac (909038964400807009581) (314755472843930845000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS002G030082F00U = N3.frac (909038964400807009581) (314755472843930845000) := rfl
  have hInt9 : (314755472843930845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (314755472843930845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (909038964400807009581 : Int) * 314755472843930845000 = (909038964400807009581 : Int) * 314755472843930845000 := rfl
  have hBridge12 : (q11EdgeS002G030082X + frequencyEdge 0) = q11EdgeS002G030082F00U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS002G030082F00LogArgument_exact : q11EdgeS002G030082F00U ^ 2 + q11EdgeS002G030082Y ^ 2 = q11EdgeS002G030082F00LogArgument := by
  have hBridge1 : q11EdgeS002G030082F00U = N3.frac (909038964400807009581) (314755472843930845000) := rfl
  have hInt2 : (314755472843930845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (314755472843930845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (99071007685206487618886951142414025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (909038964400807009581 : Int) * (909038964400807009581 : Int) * (99071007685206487618886951142414025000000 : Int) = (826351838798891673667546887097263825795561 : Int) * 314755472843930845000 * 314755472843930845000 := rfl
  have hBridge6 : (q11EdgeS002G030082F00U * q11EdgeS002G030082F00U) = N3.frac (826351838798891673667546887097263825795561) (99071007685206487618886951142414025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G030082F00U ^ 2) = (q11EdgeS002G030082F00U * q11EdgeS002G030082F00U) := pow_two q11EdgeS002G030082F00U
  have hBridge8 : (q11EdgeS002G030082F00U ^ 2) = N3.frac (826351838798891673667546887097263825795561) (99071007685206487618886951142414025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G030082Y = N3.frac (12159320057500000) (62951094568786169) := rfl
  have hInt10 : (62951094568786169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (62951094568786169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3962840307408259504755478045696561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (12159320057500000 : Int) * (12159320057500000 : Int) * (3962840307408259504755478045696561 : Int) = (147849064260721803306250000000000 : Int) * 62951094568786169 * 62951094568786169 := rfl
  have hBridge14 : (q11EdgeS002G030082Y * q11EdgeS002G030082Y) = N3.frac (147849064260721803306250000000000) (3962840307408259504755478045696561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS002G030082Y ^ 2) = (q11EdgeS002G030082Y * q11EdgeS002G030082Y) := pow_two q11EdgeS002G030082Y
  have hBridge16 : (q11EdgeS002G030082Y ^ 2) = N3.frac (147849064260721803306250000000000) (3962840307408259504755478045696561) := hBridge15.trans hBridge14
  have hInt17 : (99071007685206487618886951142414025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3962840307408259504755478045696561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (99071007685206487618886951142414025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((826351838798891673667546887097263825795561 : Int) * 3962840307408259504755478045696561 + (147849064260721803306250000000000 : Int) * 99071007685206487618886951142414025000000) * (99071007685206487618886951142414025000000 : Int) = (830048065405409718750203137097263825795561 : Int) * 99071007685206487618886951142414025000000 * 3962840307408259504755478045696561 := rfl
  have hBridge21 : ((q11EdgeS002G030082F00U ^ 2) + (q11EdgeS002G030082Y ^ 2)) = N3.frac (830048065405409718750203137097263825795561) (99071007685206487618886951142414025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G030082F00LogArgument = N3.frac (830048065405409718750203137097263825795561) (99071007685206487618886951142414025000000) := rfl
  have hInt23 : (99071007685206487618886951142414025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (99071007685206487618886951142414025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (830048065405409718750203137097263825795561 : Int) * 99071007685206487618886951142414025000000 = (830048065405409718750203137097263825795561 : Int) * 99071007685206487618886951142414025000000 := rfl
  have hBridge26 : ((q11EdgeS002G030082F00U ^ 2) + (q11EdgeS002G030082Y ^ 2)) = q11EdgeS002G030082F00LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G030082F00AtanArgument_exact : q11EdgeS002G030082F00U / q11EdgeS002G030082Y = q11EdgeS002G030082F00AtanArgument := by
  have hBridge1 : q11EdgeS002G030082F00U = N3.frac (909038964400807009581) (314755472843930845000) := rfl
  have hBridge2 : q11EdgeS002G030082Y = N3.frac (12159320057500000) (62951094568786169) := rfl
  have hInt3 : (314755472843930845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (62951094568786169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (8685228612500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (12159320057500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (909038964400807009581 : Int) * 62951094568786169 * (8685228612500000000 : Int) = (129862709200115287083 : Int) * 314755472843930845000 * (12159320057500000 : Int) := rfl
  have hBridge8 : (q11EdgeS002G030082F00U / q11EdgeS002G030082Y) = N3.frac (129862709200115287083) (8685228612500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G030082F00AtanArgument = N3.frac (129862709200115287083) (8685228612500000000) := rfl
  have hInt10 : (8685228612500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (8685228612500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (129862709200115287083 : Int) * 8685228612500000000 = (129862709200115287083 : Int) * 8685228612500000000 := rfl
  have hBridge13 : (q11EdgeS002G030082F00U / q11EdgeS002G030082Y) = q11EdgeS002G030082F00AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G030082F00LogK : Int := 3
def q11EdgeS002G030082F00LogDown : Rat := ((575753391967 : Rat) / 549755813888)
def q11EdgeS002G030082F00LogUp : Rat := ((1151506783935 : Rat) / 1099511627776)
def q11EdgeS002G030082F00LogY : Rat := ((25997578079 : Rat) / 1125509205855)
theorem q11EdgeS002G030082F00LogK_exact : logRed q11EdgeS002G030082F00LogArgument = q11EdgeS002G030082F00LogK := by
  have hBridge1 : q11EdgeS002G030082F00LogArgument = N3.frac (830048065405409718750203137097263825795561) (99071007685206487618886951142414025000000) := rfl
  have hInt2 : (99071007685206487618886951142414025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (41108111655240008300526488626562046662041 : Int) * 830048065405409718750203137097263825795561 + (-344416690100919166831172480588472834221973 : Int) * 99071007685206487618886951142414025000000 = 1 := rfl
  have hBridge4 : q11EdgeS002G030082F00LogArgument.num = (830048065405409718750203137097263825795561 : Int) ∧ q11EdgeS002G030082F00LogArgument.den = (99071007685206487618886951142414025000000 : Nat) := N3.canonical hInt2 (41108111655240008300526488626562046662041) (-344416690100919166831172480588472834221973) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 139 ≤ 830048065405409718750203137097263825795561 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (830048065405409718750203137097263825795561 : Nat) < 2 ^ (139 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 830048065405409718750203137097263825795561 = 139 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 136 ≤ 99071007685206487618886951142414025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (99071007685206487618886951142414025000000 : Nat) < 2 ^ (136 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 99071007685206487618886951142414025000000 = 136 := N3.log2 hInt8 hInt9
  have hBridge11 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt12 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt13 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge14 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (3 : Int) = (8 : Rat) := hBridge14
  have hBridge16 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge15.trans hBridge11
  have hInt17 : (99071007685206487618886951142414025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (792568061481651900951095609139312200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (830048065405409718750203137097263825795561 : Int) * 1 * (792568061481651900951095609139312200000000 : Int) = (830048065405409718750203137097263825795561 : Int) * 99071007685206487618886951142414025000000 * (8 : Int) := rfl
  have hBridge22 : (q11EdgeS002G030082F00LogArgument / pow2z (3 : Int)) = N3.frac (830048065405409718750203137097263825795561) (792568061481651900951095609139312200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (792568061481651900951095609139312200000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 792568061481651900951095609139312199999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (830048065405409718750203137097263825795561 : Int) * 3 ≤ (4 : Int) * 792568061481651900951095609139312200000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 680128049710378447553773025265457322613317 rfl
  have hBridge42 : (q11EdgeS002G030082F00LogArgument / pow2z (3 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (792568061481651900951095609139312200000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 792568061481651900951095609139312199999999 rfl
  have hInt45 : (2 : Int) * 792568061481651900951095609139312200000000 ≤ (830048065405409718750203137097263825795561 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 905008073252925354348418193013167077386683 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS002G030082F00LogArgument / pow2z (3 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (139 : Int) - 136 = 3 := rfl
  have he : (Nat.log2 q11EdgeS002G030082F00LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G030082F00LogArgument.den : Int) = 3 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 830048065405409718750203137097263825795561 : Int) - (Nat.log2 99071007685206487618886951142414025000000 : Int)) = 3
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS002G030082F00LogArgument (3) he hBridge42 hBridge46
theorem q11EdgeS002G030082F00LogDown_exact : rdn (q11EdgeS002G030082F00LogArgument / pow2z q11EdgeS002G030082F00LogK) = q11EdgeS002G030082F00LogDown := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G030082F00LogK = pow2z (3 : Int) := by simp only [q11EdgeS002G030082F00LogK]
  have hBridge8 : pow2z q11EdgeS002G030082F00LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G030082F00LogArgument = N3.frac (830048065405409718750203137097263825795561) (99071007685206487618886951142414025000000) := rfl
  have hInt10 : (99071007685206487618886951142414025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (792568061481651900951095609139312200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (830048065405409718750203137097263825795561 : Int) * 1 * (792568061481651900951095609139312200000000 : Int) = (830048065405409718750203137097263825795561 : Int) * 99071007685206487618886951142414025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS002G030082F00LogArgument / pow2z q11EdgeS002G030082F00LogK) = N3.frac (830048065405409718750203137097263825795561) (792568061481651900951095609139312200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (792568061481651900951095609139312200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1151506783934 : Int) * 792568061481651900951095609139312200000000 ≤ (830048065405409718750203137097263825795561 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 679989805352578906716151545428378505102336 rfl
  have hInt18 : (830048065405409718750203137097263825795561 : Int) * 1099511627776 < ((1151506783934 : Int)+1) * 792568061481651900951095609139312200000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 112578256129072994234944063710933694897663 rfl
  have hBridge19 : (rdn (q11EdgeS002G030082F00LogArgument / pow2z q11EdgeS002G030082F00LogK)) = N3.frac (1151506783934) 1099511627776 := root129_rdn_cert (1151506783934 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G030082F00LogDown = N3.frac (575753391967) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1151506783934 : Int) * 549755813888 = (575753391967 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS002G030082F00LogArgument / pow2z q11EdgeS002G030082F00LogK)) = q11EdgeS002G030082F00LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G030082F00LogUp_exact : rup (q11EdgeS002G030082F00LogArgument / pow2z q11EdgeS002G030082F00LogK) = q11EdgeS002G030082F00LogUp := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G030082F00LogK = pow2z (3 : Int) := by simp only [q11EdgeS002G030082F00LogK]
  have hBridge8 : pow2z q11EdgeS002G030082F00LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G030082F00LogArgument = N3.frac (830048065405409718750203137097263825795561) (99071007685206487618886951142414025000000) := rfl
  have hInt10 : (99071007685206487618886951142414025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (792568061481651900951095609139312200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (830048065405409718750203137097263825795561 : Int) * 1 * (792568061481651900951095609139312200000000 : Int) = (830048065405409718750203137097263825795561 : Int) * 99071007685206487618886951142414025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS002G030082F00LogArgument / pow2z q11EdgeS002G030082F00LogK) = N3.frac (830048065405409718750203137097263825795561) (792568061481651900951095609139312200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (792568061481651900951095609139312200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1151506783935 : Int)-1) * 792568061481651900951095609139312200000000 < (830048065405409718750203137097263825795561 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 679989805352578906716151545428378505102335 rfl
  have hInt18 : (830048065405409718750203137097263825795561 : Int) * 1099511627776 ≤ (1151506783935 : Int) * 792568061481651900951095609139312200000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 112578256129072994234944063710933694897664 rfl
  have hBridge19 : (rup (q11EdgeS002G030082F00LogArgument / pow2z q11EdgeS002G030082F00LogK)) = N3.frac (1151506783935) 1099511627776 := root129_rup_cert (1151506783935 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G030082F00LogUp = N3.frac (1151506783935) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1151506783935 : Int) * 1099511627776 = (1151506783935 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS002G030082F00LogArgument / pow2z q11EdgeS002G030082F00LogK)) = q11EdgeS002G030082F00LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G030082F00LogY_exact : logCoordinate q11EdgeS002G030082F00LogDown = q11EdgeS002G030082F00LogY := by
  have hBridge1 : q11EdgeS002G030082F00LogDown = N3.frac (575753391967) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((575753391967 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (25997578079 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS002G030082F00LogDown - (1 : Rat)) = N3.frac (25997578079) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((575753391967 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (1125509205855 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS002G030082F00LogDown + (1 : Rat)) = N3.frac (1125509205855) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1125509205855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1125509205855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (25997578079 : Int) * 549755813888 * (1125509205855 : Int) = (25997578079 : Int) * 549755813888 * (1125509205855 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G030082F00LogDown - (1 : Rat)) / (q11EdgeS002G030082F00LogDown + (1 : Rat))) = N3.frac (25997578079) (1125509205855) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G030082F00LogDown = ((q11EdgeS002G030082F00LogDown - (1 : Rat)) / (q11EdgeS002G030082F00LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G030082F00LogDown = N3.frac (25997578079) (1125509205855) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G030082F00LogY = N3.frac (25997578079) (1125509205855) := rfl
  have hInt23 : (1125509205855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1125509205855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (25997578079 : Int) * 1125509205855 = (25997578079 : Int) * 1125509205855 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G030082F00LogDown = q11EdgeS002G030082F00LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G030082F00LogH0 : Rat := ((7612802391373590472960746803593434968519676574439983768374284966503917062365458007052530190273142798657163105896593650204 : Rat) / 7611448284992785409337758523159191975016671728208018307618250487864003760773921210774716880481108418985679044613955078125)
def q11EdgeS002G030082F00LogH1 : Rat := ((2003489183823414706075407933420801956317537654707995294726535016578429582992968378726456342897519 : Rat) / 6008543336121457707266077955095925363856384161635902618414505051567329624772711307566224730078125)
def q11EdgeS002G030082F00LogH2 : Rat := ((949000928653910577386964329592704261957984625085575413622973707802741984 : Rat) / 4743196257830686543335627342321338932025470263025994919905047366321078125)
def q11EdgeS002G030082F00LogH3 : Rat := ((535124967773718062213882396834282235161514032599 : Rat) / 3744320292249324653602401514186027199154975118125)
def q11EdgeS002G030082F00LogH4 : Rat := ((46937924456907891384052 : Rat) / 422256990821450922093675)
def q11EdgeS002G030082F00LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G030082F00LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G030082F00LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G030082F00LogP1 : Rat := ((675874065973701330241 : Rat) / 1266770972464352766281025)
def q11EdgeS002G030082F00LogP2 : Rat := ((456805753055823178279878479843092941118081 : Rat) / 1604708696678281994401029220365440228209275050625)
def q11EdgeS002G030082F00LogP3 : Rat := ((308743161678017752837437955299969962313331552191737555557187521 : Rat) / 2032798396213151375715268860994859542296630112725426394245020299851890625)
def q11EdgeS002G030082F00LogP4 : Rat := ((208671496024897706981102494699705882108492048364422891105171846720733996146385122561 : Rat) / 2575090001194910445971176266469682298795593212129672550749073593528855553474019131814096312890625)
def q11EdgeS002G030082F00LogP5 : Rat := ((141035652471162667689319062217781300182944560988730130165314315974076319546032893524473242066137520667201 : Rat) / 3262049264996908032573325081353939417864287883517722131836393066227430183188823376046307234491903608136719590548837890625)
def q11EdgeS002G030082F00LogP6 : Rat := ((95322339882938609910002700084107963224564279736841107957892390691417027413655314383327524758091275630970755216560243558125441 : Rat) / 4132269319646760365363817295647506591594853600960770360409351373882195748085494599682682534631140657485198920227746447691822893031311386962890625)
theorem q11EdgeS002G030082F00LogH6_exact : hsum (q11EdgeS002G030082F00LogY ^ 2) 6 0 = q11EdgeS002G030082F00LogH6 := by
  have hBridge1 : q11EdgeS002G030082F00LogY = N3.frac (25997578079) (1125509205855) := rfl
  have hInt2 : (1125509205855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1125509205855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1266770972464352766281025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (25997578079 : Int) * (25997578079 : Int) * (1266770972464352766281025 : Int) = (675874065973701330241 : Int) * 1125509205855 * 1125509205855 := rfl
  have hBridge6 : (q11EdgeS002G030082F00LogY * q11EdgeS002G030082F00LogY) = N3.frac (675874065973701330241) (1266770972464352766281025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G030082F00LogY ^ 2) = (q11EdgeS002G030082F00LogY * q11EdgeS002G030082F00LogY) := pow_two q11EdgeS002G030082F00LogY
  have hBridge8 : (q11EdgeS002G030082F00LogY ^ 2) = N3.frac (675874065973701330241) (1266770972464352766281025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G030082F00LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G030082F00LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G030082F00LogH5_exact : hsum (q11EdgeS002G030082F00LogY ^ 2) 5 1 = q11EdgeS002G030082F00LogH5 := by
  have hBridge1 : q11EdgeS002G030082F00LogY = N3.frac (25997578079) (1125509205855) := rfl
  have hInt2 : (1125509205855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1125509205855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1266770972464352766281025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (25997578079 : Int) * (25997578079 : Int) * (1266770972464352766281025 : Int) = (675874065973701330241 : Int) * 1125509205855 * 1125509205855 := rfl
  have hBridge6 : (q11EdgeS002G030082F00LogY * q11EdgeS002G030082F00LogY) = N3.frac (675874065973701330241) (1266770972464352766281025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G030082F00LogY ^ 2) = (q11EdgeS002G030082F00LogY * q11EdgeS002G030082F00LogY) := pow_two q11EdgeS002G030082F00LogY
  have hBridge8 : (q11EdgeS002G030082F00LogY ^ 2) = N3.frac (675874065973701330241) (1266770972464352766281025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G030082F00LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G030082F00LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (1266770972464352766281025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (675874065973701330241 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1266770972464352766281025 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G030082F00LogY ^ 2) * q11EdgeS002G030082F00LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G030082F00LogY ^ 2) * q11EdgeS002G030082F00LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G030082F00LogY ^ 2) * q11EdgeS002G030082F00LogH6)) = q11EdgeS002G030082F00LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G030082F00LogY ^ 2) 5 0 q11EdgeS002G030082F00LogH6 q11EdgeS002G030082F00LogH5 q11EdgeS002G030082F00LogH6_exact hBridge32
theorem q11EdgeS002G030082F00LogH4_exact : hsum (q11EdgeS002G030082F00LogY ^ 2) 4 2 = q11EdgeS002G030082F00LogH4 := by
  have hBridge1 : q11EdgeS002G030082F00LogY = N3.frac (25997578079) (1125509205855) := rfl
  have hInt2 : (1125509205855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1125509205855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1266770972464352766281025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (25997578079 : Int) * (25997578079 : Int) * (1266770972464352766281025 : Int) = (675874065973701330241 : Int) * 1125509205855 * 1125509205855 := rfl
  have hBridge6 : (q11EdgeS002G030082F00LogY * q11EdgeS002G030082F00LogY) = N3.frac (675874065973701330241) (1266770972464352766281025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G030082F00LogY ^ 2) = (q11EdgeS002G030082F00LogY * q11EdgeS002G030082F00LogY) := pow_two q11EdgeS002G030082F00LogY
  have hBridge8 : (q11EdgeS002G030082F00LogY ^ 2) = N3.frac (675874065973701330241) (1266770972464352766281025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G030082F00LogH4 = N3.frac (46937924456907891384052) (422256990821450922093675) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G030082F00LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (1266770972464352766281025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1266770972464352766281025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (675874065973701330241 : Int) * (1 : Int) * (1266770972464352766281025 : Int) = (61443096906700120931 : Int) * 1266770972464352766281025 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G030082F00LogY ^ 2) * q11EdgeS002G030082F00LogH5) = N3.frac (61443096906700120931) (1266770972464352766281025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1266770972464352766281025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (422256990821450922093675 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1266770972464352766281025 + (61443096906700120931 : Int) * 9) * (422256990821450922093675 : Int) = (46937924456907891384052 : Int) * 9 * 1266770972464352766281025 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G030082F00LogY ^ 2) * q11EdgeS002G030082F00LogH5)) = N3.frac (46937924456907891384052) (422256990821450922093675) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (422256990821450922093675 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (422256990821450922093675 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (46937924456907891384052 : Int) * 422256990821450922093675 = (46937924456907891384052 : Int) * 422256990821450922093675 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G030082F00LogY ^ 2) * q11EdgeS002G030082F00LogH5)) = q11EdgeS002G030082F00LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G030082F00LogY ^ 2) 4 1 q11EdgeS002G030082F00LogH5 q11EdgeS002G030082F00LogH4 q11EdgeS002G030082F00LogH5_exact hBridge32
theorem q11EdgeS002G030082F00LogH3_exact : hsum (q11EdgeS002G030082F00LogY ^ 2) 3 3 = q11EdgeS002G030082F00LogH3 := by
  have hBridge1 : q11EdgeS002G030082F00LogY = N3.frac (25997578079) (1125509205855) := rfl
  have hInt2 : (1125509205855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1125509205855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1266770972464352766281025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (25997578079 : Int) * (25997578079 : Int) * (1266770972464352766281025 : Int) = (675874065973701330241 : Int) * 1125509205855 * 1125509205855 := rfl
  have hBridge6 : (q11EdgeS002G030082F00LogY * q11EdgeS002G030082F00LogY) = N3.frac (675874065973701330241) (1266770972464352766281025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G030082F00LogY ^ 2) = (q11EdgeS002G030082F00LogY * q11EdgeS002G030082F00LogY) := pow_two q11EdgeS002G030082F00LogY
  have hBridge8 : (q11EdgeS002G030082F00LogY ^ 2) = N3.frac (675874065973701330241) (1266770972464352766281025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G030082F00LogH3 = N3.frac (535124967773718062213882396834282235161514032599) (3744320292249324653602401514186027199154975118125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G030082F00LogH4 = N3.frac (46937924456907891384052) (422256990821450922093675) := rfl
  have hInt19 : (1266770972464352766281025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (422256990821450922093675 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (534902898892760664800343073455146742736425016875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (675874065973701330241 : Int) * (46937924456907891384052 : Int) * (534902898892760664800343073455146742736425016875 : Int) = (31724125851056773362760482733641775012716532 : Int) * 1266770972464352766281025 * 422256990821450922093675 := rfl
  have hBridge23 : ((q11EdgeS002G030082F00LogY ^ 2) * q11EdgeS002G030082F00LogH4) = N3.frac (31724125851056773362760482733641775012716532) (534902898892760664800343073455146742736425016875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (534902898892760664800343073455146742736425016875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (3744320292249324653602401514186027199154975118125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 534902898892760664800343073455146742736425016875 + (31724125851056773362760482733641775012716532 : Int) * 7) * (3744320292249324653602401514186027199154975118125 : Int) = (535124967773718062213882396834282235161514032599 : Int) * 7 * 534902898892760664800343073455146742736425016875 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G030082F00LogY ^ 2) * q11EdgeS002G030082F00LogH4)) = N3.frac (535124967773718062213882396834282235161514032599) (3744320292249324653602401514186027199154975118125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (3744320292249324653602401514186027199154975118125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3744320292249324653602401514186027199154975118125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (535124967773718062213882396834282235161514032599 : Int) * 3744320292249324653602401514186027199154975118125 = (535124967773718062213882396834282235161514032599 : Int) * 3744320292249324653602401514186027199154975118125 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G030082F00LogY ^ 2) * q11EdgeS002G030082F00LogH4)) = q11EdgeS002G030082F00LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G030082F00LogY ^ 2) 3 2 q11EdgeS002G030082F00LogH4 q11EdgeS002G030082F00LogH3 q11EdgeS002G030082F00LogH4_exact hBridge32
theorem q11EdgeS002G030082F00LogH2_exact : hsum (q11EdgeS002G030082F00LogY ^ 2) 2 4 = q11EdgeS002G030082F00LogH2 := by
  have hBridge1 : q11EdgeS002G030082F00LogY = N3.frac (25997578079) (1125509205855) := rfl
  have hInt2 : (1125509205855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1125509205855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1266770972464352766281025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (25997578079 : Int) * (25997578079 : Int) * (1266770972464352766281025 : Int) = (675874065973701330241 : Int) * 1125509205855 * 1125509205855 := rfl
  have hBridge6 : (q11EdgeS002G030082F00LogY * q11EdgeS002G030082F00LogY) = N3.frac (675874065973701330241) (1266770972464352766281025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G030082F00LogY ^ 2) = (q11EdgeS002G030082F00LogY * q11EdgeS002G030082F00LogY) := pow_two q11EdgeS002G030082F00LogY
  have hBridge8 : (q11EdgeS002G030082F00LogY ^ 2) = N3.frac (675874065973701330241) (1266770972464352766281025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G030082F00LogH2 = N3.frac (949000928653910577386964329592704261957984625085575413622973707802741984) (4743196257830686543335627342321338932025470263025994919905047366321078125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G030082F00LogH3 = N3.frac (535124967773718062213882396834282235161514032599) (3744320292249324653602401514186027199154975118125) := rfl
  have hInt19 : (1266770972464352766281025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3744320292249324653602401514186027199154975118125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4743196257830686543335627342321338932025470263025994919905047366321078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (675874065973701330241 : Int) * (535124967773718062213882396834282235161514032599 : Int) * (4743196257830686543335627342321338932025470263025994919905047366321078125 : Int) = (361677087773268719838861128436475552890572480376429641964234538526359 : Int) * 1266770972464352766281025 * 3744320292249324653602401514186027199154975118125 := rfl
  have hBridge23 : ((q11EdgeS002G030082F00LogY ^ 2) * q11EdgeS002G030082F00LogH3) = N3.frac (361677087773268719838861128436475552890572480376429641964234538526359) (4743196257830686543335627342321338932025470263025994919905047366321078125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4743196257830686543335627342321338932025470263025994919905047366321078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (4743196257830686543335627342321338932025470263025994919905047366321078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 4743196257830686543335627342321338932025470263025994919905047366321078125 + (361677087773268719838861128436475552890572480376429641964234538526359 : Int) * 5) * (4743196257830686543335627342321338932025470263025994919905047366321078125 : Int) = (949000928653910577386964329592704261957984625085575413622973707802741984 : Int) * 5 * 4743196257830686543335627342321338932025470263025994919905047366321078125 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G030082F00LogY ^ 2) * q11EdgeS002G030082F00LogH3)) = N3.frac (949000928653910577386964329592704261957984625085575413622973707802741984) (4743196257830686543335627342321338932025470263025994919905047366321078125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (4743196257830686543335627342321338932025470263025994919905047366321078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4743196257830686543335627342321338932025470263025994919905047366321078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (949000928653910577386964329592704261957984625085575413622973707802741984 : Int) * 4743196257830686543335627342321338932025470263025994919905047366321078125 = (949000928653910577386964329592704261957984625085575413622973707802741984 : Int) * 4743196257830686543335627342321338932025470263025994919905047366321078125 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G030082F00LogY ^ 2) * q11EdgeS002G030082F00LogH3)) = q11EdgeS002G030082F00LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G030082F00LogY ^ 2) 2 3 q11EdgeS002G030082F00LogH3 q11EdgeS002G030082F00LogH2 q11EdgeS002G030082F00LogH3_exact hBridge32
theorem q11EdgeS002G030082F00LogH1_exact : hsum (q11EdgeS002G030082F00LogY ^ 2) 1 5 = q11EdgeS002G030082F00LogH1 := by
  have hBridge1 : q11EdgeS002G030082F00LogY = N3.frac (25997578079) (1125509205855) := rfl
  have hInt2 : (1125509205855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1125509205855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1266770972464352766281025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (25997578079 : Int) * (25997578079 : Int) * (1266770972464352766281025 : Int) = (675874065973701330241 : Int) * 1125509205855 * 1125509205855 := rfl
  have hBridge6 : (q11EdgeS002G030082F00LogY * q11EdgeS002G030082F00LogY) = N3.frac (675874065973701330241) (1266770972464352766281025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G030082F00LogY ^ 2) = (q11EdgeS002G030082F00LogY * q11EdgeS002G030082F00LogY) := pow_two q11EdgeS002G030082F00LogY
  have hBridge8 : (q11EdgeS002G030082F00LogY ^ 2) = N3.frac (675874065973701330241) (1266770972464352766281025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G030082F00LogH1 = N3.frac (2003489183823414706075407933420801956317537654707995294726535016578429582992968378726456342897519) (6008543336121457707266077955095925363856384161635902618414505051567329624772711307566224730078125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G030082F00LogH2 = N3.frac (949000928653910577386964329592704261957984625085575413622973707802741984) (4743196257830686543335627342321338932025470263025994919905047366321078125) := rfl
  have hInt19 : (1266770972464352766281025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4743196257830686543335627342321338932025470263025994919905047366321078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (6008543336121457707266077955095925363856384161635902618414505051567329624772711307566224730078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (675874065973701330241 : Int) * (949000928653910577386964329592704261957984625085575413622973707802741984 : Int) * (6008543336121457707266077955095925363856384161635902618414505051567329624772711307566224730078125 : Int) = (641405116262136986715281722160168365409600829361088588366666055986374735397942871048099538144 : Int) * 1266770972464352766281025 * 4743196257830686543335627342321338932025470263025994919905047366321078125 := rfl
  have hBridge23 : ((q11EdgeS002G030082F00LogY ^ 2) * q11EdgeS002G030082F00LogH2) = N3.frac (641405116262136986715281722160168365409600829361088588366666055986374735397942871048099538144) (6008543336121457707266077955095925363856384161635902618414505051567329624772711307566224730078125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (6008543336121457707266077955095925363856384161635902618414505051567329624772711307566224730078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (6008543336121457707266077955095925363856384161635902618414505051567329624772711307566224730078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 6008543336121457707266077955095925363856384161635902618414505051567329624772711307566224730078125 + (641405116262136986715281722160168365409600829361088588366666055986374735397942871048099538144 : Int) * 3) * (6008543336121457707266077955095925363856384161635902618414505051567329624772711307566224730078125 : Int) = (2003489183823414706075407933420801956317537654707995294726535016578429582992968378726456342897519 : Int) * 3 * 6008543336121457707266077955095925363856384161635902618414505051567329624772711307566224730078125 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G030082F00LogY ^ 2) * q11EdgeS002G030082F00LogH2)) = N3.frac (2003489183823414706075407933420801956317537654707995294726535016578429582992968378726456342897519) (6008543336121457707266077955095925363856384161635902618414505051567329624772711307566224730078125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (6008543336121457707266077955095925363856384161635902618414505051567329624772711307566224730078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (6008543336121457707266077955095925363856384161635902618414505051567329624772711307566224730078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2003489183823414706075407933420801956317537654707995294726535016578429582992968378726456342897519 : Int) * 6008543336121457707266077955095925363856384161635902618414505051567329624772711307566224730078125 = (2003489183823414706075407933420801956317537654707995294726535016578429582992968378726456342897519 : Int) * 6008543336121457707266077955095925363856384161635902618414505051567329624772711307566224730078125 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G030082F00LogY ^ 2) * q11EdgeS002G030082F00LogH2)) = q11EdgeS002G030082F00LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G030082F00LogY ^ 2) 1 4 q11EdgeS002G030082F00LogH2 q11EdgeS002G030082F00LogH1 q11EdgeS002G030082F00LogH2_exact hBridge32
theorem q11EdgeS002G030082F00LogH0_exact : hsum (q11EdgeS002G030082F00LogY ^ 2) 0 6 = q11EdgeS002G030082F00LogH0 := by
  have hBridge1 : q11EdgeS002G030082F00LogY = N3.frac (25997578079) (1125509205855) := rfl
  have hInt2 : (1125509205855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1125509205855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1266770972464352766281025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (25997578079 : Int) * (25997578079 : Int) * (1266770972464352766281025 : Int) = (675874065973701330241 : Int) * 1125509205855 * 1125509205855 := rfl
  have hBridge6 : (q11EdgeS002G030082F00LogY * q11EdgeS002G030082F00LogY) = N3.frac (675874065973701330241) (1266770972464352766281025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G030082F00LogY ^ 2) = (q11EdgeS002G030082F00LogY * q11EdgeS002G030082F00LogY) := pow_two q11EdgeS002G030082F00LogY
  have hBridge8 : (q11EdgeS002G030082F00LogY ^ 2) = N3.frac (675874065973701330241) (1266770972464352766281025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G030082F00LogH0 = N3.frac (7612802391373590472960746803593434968519676574439983768374284966503917062365458007052530190273142798657163105896593650204) (7611448284992785409337758523159191975016671728208018307618250487864003760773921210774716880481108418985679044613955078125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G030082F00LogH1 = N3.frac (2003489183823414706075407933420801956317537654707995294726535016578429582992968378726456342897519) (6008543336121457707266077955095925363856384161635902618414505051567329624772711307566224730078125) := rfl
  have hInt19 : (1266770972464352766281025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (6008543336121457707266077955095925363856384161635902618414505051567329624772711307566224730078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (7611448284992785409337758523159191975016671728208018307618250487864003760773921210774716880481108418985679044613955078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (675874065973701330241 : Int) * (2003489183823414706075407933420801956317537654707995294726535016578429582992968378726456342897519 : Int) * (7611448284992785409337758523159191975016671728208018307618250487864003760773921210774716880481108418985679044613955078125 : Int) = (1354106380805063622988280434242993503004846231965460756034478639913301591536796277813309792034379671484061282638572079 : Int) * 1266770972464352766281025 * 6008543336121457707266077955095925363856384161635902618414505051567329624772711307566224730078125 := rfl
  have hBridge23 : ((q11EdgeS002G030082F00LogY ^ 2) * q11EdgeS002G030082F00LogH1) = N3.frac (1354106380805063622988280434242993503004846231965460756034478639913301591536796277813309792034379671484061282638572079) (7611448284992785409337758523159191975016671728208018307618250487864003760773921210774716880481108418985679044613955078125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (7611448284992785409337758523159191975016671728208018307618250487864003760773921210774716880481108418985679044613955078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (7611448284992785409337758523159191975016671728208018307618250487864003760773921210774716880481108418985679044613955078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 7611448284992785409337758523159191975016671728208018307618250487864003760773921210774716880481108418985679044613955078125 + (1354106380805063622988280434242993503004846231965460756034478639913301591536796277813309792034379671484061282638572079 : Int) * 1) * (7611448284992785409337758523159191975016671728208018307618250487864003760773921210774716880481108418985679044613955078125 : Int) = (7612802391373590472960746803593434968519676574439983768374284966503917062365458007052530190273142798657163105896593650204 : Int) * 1 * 7611448284992785409337758523159191975016671728208018307618250487864003760773921210774716880481108418985679044613955078125 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G030082F00LogY ^ 2) * q11EdgeS002G030082F00LogH1)) = N3.frac (7612802391373590472960746803593434968519676574439983768374284966503917062365458007052530190273142798657163105896593650204) (7611448284992785409337758523159191975016671728208018307618250487864003760773921210774716880481108418985679044613955078125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (7611448284992785409337758523159191975016671728208018307618250487864003760773921210774716880481108418985679044613955078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (7611448284992785409337758523159191975016671728208018307618250487864003760773921210774716880481108418985679044613955078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (7612802391373590472960746803593434968519676574439983768374284966503917062365458007052530190273142798657163105896593650204 : Int) * 7611448284992785409337758523159191975016671728208018307618250487864003760773921210774716880481108418985679044613955078125 = (7612802391373590472960746803593434968519676574439983768374284966503917062365458007052530190273142798657163105896593650204 : Int) * 7611448284992785409337758523159191975016671728208018307618250487864003760773921210774716880481108418985679044613955078125 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G030082F00LogY ^ 2) * q11EdgeS002G030082F00LogH1)) = q11EdgeS002G030082F00LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G030082F00LogY ^ 2) 0 5 q11EdgeS002G030082F00LogH1 q11EdgeS002G030082F00LogH0 q11EdgeS002G030082F00LogH1_exact hBridge32
theorem q11EdgeS002G030082F00LogP0_exact : (q11EdgeS002G030082F00LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G030082F00LogP0 := by
  have hBridge1 : q11EdgeS002G030082F00LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G030082F00LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G030082F00LogP1_exact : (q11EdgeS002G030082F00LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G030082F00LogP1 := by
  have hBridge1 : q11EdgeS002G030082F00LogP1 = N3.frac (675874065973701330241) (1266770972464352766281025) := rfl
  have hBridge2 : q11EdgeS002G030082F00LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G030082F00LogY = N3.frac (25997578079) (1125509205855) := rfl
  have hInt4 : (1125509205855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1125509205855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1266770972464352766281025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (25997578079 : Int) * (25997578079 : Int) * (1266770972464352766281025 : Int) = (675874065973701330241 : Int) * 1125509205855 * 1125509205855 := rfl
  have hBridge8 : (q11EdgeS002G030082F00LogY * q11EdgeS002G030082F00LogY) = N3.frac (675874065973701330241) (1266770972464352766281025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G030082F00LogY ^ 2) = (q11EdgeS002G030082F00LogY * q11EdgeS002G030082F00LogY) := pow_two q11EdgeS002G030082F00LogY
  have hBridge10 : (q11EdgeS002G030082F00LogY ^ 2) = N3.frac (675874065973701330241) (1266770972464352766281025) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1266770972464352766281025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1266770972464352766281025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (675874065973701330241 : Int) * (1266770972464352766281025 : Int) = (675874065973701330241 : Int) * 1 * 1266770972464352766281025 := rfl
  have hBridge15 : (q11EdgeS002G030082F00LogP0 * (q11EdgeS002G030082F00LogY ^ 2)) = N3.frac (675874065973701330241) (1266770972464352766281025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1266770972464352766281025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1266770972464352766281025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (675874065973701330241 : Int) * 1266770972464352766281025 = (675874065973701330241 : Int) * 1266770972464352766281025 := rfl
  have hBridge19 : (q11EdgeS002G030082F00LogP0 * (q11EdgeS002G030082F00LogY ^ 2)) = q11EdgeS002G030082F00LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G030082F00LogY ^ 2) 0 q11EdgeS002G030082F00LogP0 q11EdgeS002G030082F00LogP1 q11EdgeS002G030082F00LogP0_exact hBridge19
theorem q11EdgeS002G030082F00LogP2_exact : (q11EdgeS002G030082F00LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G030082F00LogP2 := by
  have hBridge1 : q11EdgeS002G030082F00LogP2 = N3.frac (456805753055823178279878479843092941118081) (1604708696678281994401029220365440228209275050625) := rfl
  have hBridge2 : q11EdgeS002G030082F00LogP1 = N3.frac (675874065973701330241) (1266770972464352766281025) := rfl
  have hBridge3 : q11EdgeS002G030082F00LogY = N3.frac (25997578079) (1125509205855) := rfl
  have hInt4 : (1125509205855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1125509205855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1266770972464352766281025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (25997578079 : Int) * (25997578079 : Int) * (1266770972464352766281025 : Int) = (675874065973701330241 : Int) * 1125509205855 * 1125509205855 := rfl
  have hBridge8 : (q11EdgeS002G030082F00LogY * q11EdgeS002G030082F00LogY) = N3.frac (675874065973701330241) (1266770972464352766281025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G030082F00LogY ^ 2) = (q11EdgeS002G030082F00LogY * q11EdgeS002G030082F00LogY) := pow_two q11EdgeS002G030082F00LogY
  have hBridge10 : (q11EdgeS002G030082F00LogY ^ 2) = N3.frac (675874065973701330241) (1266770972464352766281025) := hBridge9.trans hBridge8
  have hInt11 : (1266770972464352766281025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1266770972464352766281025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1604708696678281994401029220365440228209275050625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (675874065973701330241 : Int) * (675874065973701330241 : Int) * (1604708696678281994401029220365440228209275050625 : Int) = (456805753055823178279878479843092941118081 : Int) * 1266770972464352766281025 * 1266770972464352766281025 := rfl
  have hBridge15 : (q11EdgeS002G030082F00LogP1 * (q11EdgeS002G030082F00LogY ^ 2)) = N3.frac (456805753055823178279878479843092941118081) (1604708696678281994401029220365440228209275050625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1604708696678281994401029220365440228209275050625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1604708696678281994401029220365440228209275050625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (456805753055823178279878479843092941118081 : Int) * 1604708696678281994401029220365440228209275050625 = (456805753055823178279878479843092941118081 : Int) * 1604708696678281994401029220365440228209275050625 := rfl
  have hBridge19 : (q11EdgeS002G030082F00LogP1 * (q11EdgeS002G030082F00LogY ^ 2)) = q11EdgeS002G030082F00LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G030082F00LogY ^ 2) 1 q11EdgeS002G030082F00LogP1 q11EdgeS002G030082F00LogP2 q11EdgeS002G030082F00LogP1_exact hBridge19
theorem q11EdgeS002G030082F00LogP3_exact : (q11EdgeS002G030082F00LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G030082F00LogP3 := by
  have hBridge1 : q11EdgeS002G030082F00LogP3 = N3.frac (308743161678017752837437955299969962313331552191737555557187521) (2032798396213151375715268860994859542296630112725426394245020299851890625) := rfl
  have hBridge2 : q11EdgeS002G030082F00LogP2 = N3.frac (456805753055823178279878479843092941118081) (1604708696678281994401029220365440228209275050625) := rfl
  have hBridge3 : q11EdgeS002G030082F00LogY = N3.frac (25997578079) (1125509205855) := rfl
  have hInt4 : (1125509205855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1125509205855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1266770972464352766281025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (25997578079 : Int) * (25997578079 : Int) * (1266770972464352766281025 : Int) = (675874065973701330241 : Int) * 1125509205855 * 1125509205855 := rfl
  have hBridge8 : (q11EdgeS002G030082F00LogY * q11EdgeS002G030082F00LogY) = N3.frac (675874065973701330241) (1266770972464352766281025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G030082F00LogY ^ 2) = (q11EdgeS002G030082F00LogY * q11EdgeS002G030082F00LogY) := pow_two q11EdgeS002G030082F00LogY
  have hBridge10 : (q11EdgeS002G030082F00LogY ^ 2) = N3.frac (675874065973701330241) (1266770972464352766281025) := hBridge9.trans hBridge8
  have hInt11 : (1604708696678281994401029220365440228209275050625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1266770972464352766281025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2032798396213151375715268860994859542296630112725426394245020299851890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (456805753055823178279878479843092941118081 : Int) * (675874065973701330241 : Int) * (2032798396213151375715268860994859542296630112725426394245020299851890625 : Int) = (308743161678017752837437955299969962313331552191737555557187521 : Int) * 1604708696678281994401029220365440228209275050625 * 1266770972464352766281025 := rfl
  have hBridge15 : (q11EdgeS002G030082F00LogP2 * (q11EdgeS002G030082F00LogY ^ 2)) = N3.frac (308743161678017752837437955299969962313331552191737555557187521) (2032798396213151375715268860994859542296630112725426394245020299851890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2032798396213151375715268860994859542296630112725426394245020299851890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2032798396213151375715268860994859542296630112725426394245020299851890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (308743161678017752837437955299969962313331552191737555557187521 : Int) * 2032798396213151375715268860994859542296630112725426394245020299851890625 = (308743161678017752837437955299969962313331552191737555557187521 : Int) * 2032798396213151375715268860994859542296630112725426394245020299851890625 := rfl
  have hBridge19 : (q11EdgeS002G030082F00LogP2 * (q11EdgeS002G030082F00LogY ^ 2)) = q11EdgeS002G030082F00LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G030082F00LogY ^ 2) 2 q11EdgeS002G030082F00LogP2 q11EdgeS002G030082F00LogP3 q11EdgeS002G030082F00LogP2_exact hBridge19
theorem q11EdgeS002G030082F00LogP4_exact : (q11EdgeS002G030082F00LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G030082F00LogP4 := by
  have hBridge1 : q11EdgeS002G030082F00LogP4 = N3.frac (208671496024897706981102494699705882108492048364422891105171846720733996146385122561) (2575090001194910445971176266469682298795593212129672550749073593528855553474019131814096312890625) := rfl
  have hBridge2 : q11EdgeS002G030082F00LogP3 = N3.frac (308743161678017752837437955299969962313331552191737555557187521) (2032798396213151375715268860994859542296630112725426394245020299851890625) := rfl
  have hBridge3 : q11EdgeS002G030082F00LogY = N3.frac (25997578079) (1125509205855) := rfl
  have hInt4 : (1125509205855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1125509205855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1266770972464352766281025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (25997578079 : Int) * (25997578079 : Int) * (1266770972464352766281025 : Int) = (675874065973701330241 : Int) * 1125509205855 * 1125509205855 := rfl
  have hBridge8 : (q11EdgeS002G030082F00LogY * q11EdgeS002G030082F00LogY) = N3.frac (675874065973701330241) (1266770972464352766281025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G030082F00LogY ^ 2) = (q11EdgeS002G030082F00LogY * q11EdgeS002G030082F00LogY) := pow_two q11EdgeS002G030082F00LogY
  have hBridge10 : (q11EdgeS002G030082F00LogY ^ 2) = N3.frac (675874065973701330241) (1266770972464352766281025) := hBridge9.trans hBridge8
  have hInt11 : (2032798396213151375715268860994859542296630112725426394245020299851890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1266770972464352766281025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2575090001194910445971176266469682298795593212129672550749073593528855553474019131814096312890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (308743161678017752837437955299969962313331552191737555557187521 : Int) * (675874065973701330241 : Int) * (2575090001194910445971176266469682298795593212129672550749073593528855553474019131814096312890625 : Int) = (208671496024897706981102494699705882108492048364422891105171846720733996146385122561 : Int) * 2032798396213151375715268860994859542296630112725426394245020299851890625 * 1266770972464352766281025 := rfl
  have hBridge15 : (q11EdgeS002G030082F00LogP3 * (q11EdgeS002G030082F00LogY ^ 2)) = N3.frac (208671496024897706981102494699705882108492048364422891105171846720733996146385122561) (2575090001194910445971176266469682298795593212129672550749073593528855553474019131814096312890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2575090001194910445971176266469682298795593212129672550749073593528855553474019131814096312890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2575090001194910445971176266469682298795593212129672550749073593528855553474019131814096312890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (208671496024897706981102494699705882108492048364422891105171846720733996146385122561 : Int) * 2575090001194910445971176266469682298795593212129672550749073593528855553474019131814096312890625 = (208671496024897706981102494699705882108492048364422891105171846720733996146385122561 : Int) * 2575090001194910445971176266469682298795593212129672550749073593528855553474019131814096312890625 := rfl
  have hBridge19 : (q11EdgeS002G030082F00LogP3 * (q11EdgeS002G030082F00LogY ^ 2)) = q11EdgeS002G030082F00LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G030082F00LogY ^ 2) 3 q11EdgeS002G030082F00LogP3 q11EdgeS002G030082F00LogP4 q11EdgeS002G030082F00LogP3_exact hBridge19
theorem q11EdgeS002G030082F00LogP5_exact : (q11EdgeS002G030082F00LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G030082F00LogP5 := by
  have hBridge1 : q11EdgeS002G030082F00LogP5 = N3.frac (141035652471162667689319062217781300182944560988730130165314315974076319546032893524473242066137520667201) (3262049264996908032573325081353939417864287883517722131836393066227430183188823376046307234491903608136719590548837890625) := rfl
  have hBridge2 : q11EdgeS002G030082F00LogP4 = N3.frac (208671496024897706981102494699705882108492048364422891105171846720733996146385122561) (2575090001194910445971176266469682298795593212129672550749073593528855553474019131814096312890625) := rfl
  have hBridge3 : q11EdgeS002G030082F00LogY = N3.frac (25997578079) (1125509205855) := rfl
  have hInt4 : (1125509205855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1125509205855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1266770972464352766281025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (25997578079 : Int) * (25997578079 : Int) * (1266770972464352766281025 : Int) = (675874065973701330241 : Int) * 1125509205855 * 1125509205855 := rfl
  have hBridge8 : (q11EdgeS002G030082F00LogY * q11EdgeS002G030082F00LogY) = N3.frac (675874065973701330241) (1266770972464352766281025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G030082F00LogY ^ 2) = (q11EdgeS002G030082F00LogY * q11EdgeS002G030082F00LogY) := pow_two q11EdgeS002G030082F00LogY
  have hBridge10 : (q11EdgeS002G030082F00LogY ^ 2) = N3.frac (675874065973701330241) (1266770972464352766281025) := hBridge9.trans hBridge8
  have hInt11 : (2575090001194910445971176266469682298795593212129672550749073593528855553474019131814096312890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1266770972464352766281025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3262049264996908032573325081353939417864287883517722131836393066227430183188823376046307234491903608136719590548837890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (208671496024897706981102494699705882108492048364422891105171846720733996146385122561 : Int) * (675874065973701330241 : Int) * (3262049264996908032573325081353939417864287883517722131836393066227430183188823376046307234491903608136719590548837890625 : Int) = (141035652471162667689319062217781300182944560988730130165314315974076319546032893524473242066137520667201 : Int) * 2575090001194910445971176266469682298795593212129672550749073593528855553474019131814096312890625 * 1266770972464352766281025 := rfl
  have hBridge15 : (q11EdgeS002G030082F00LogP4 * (q11EdgeS002G030082F00LogY ^ 2)) = N3.frac (141035652471162667689319062217781300182944560988730130165314315974076319546032893524473242066137520667201) (3262049264996908032573325081353939417864287883517722131836393066227430183188823376046307234491903608136719590548837890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3262049264996908032573325081353939417864287883517722131836393066227430183188823376046307234491903608136719590548837890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3262049264996908032573325081353939417864287883517722131836393066227430183188823376046307234491903608136719590548837890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (141035652471162667689319062217781300182944560988730130165314315974076319546032893524473242066137520667201 : Int) * 3262049264996908032573325081353939417864287883517722131836393066227430183188823376046307234491903608136719590548837890625 = (141035652471162667689319062217781300182944560988730130165314315974076319546032893524473242066137520667201 : Int) * 3262049264996908032573325081353939417864287883517722131836393066227430183188823376046307234491903608136719590548837890625 := rfl
  have hBridge19 : (q11EdgeS002G030082F00LogP4 * (q11EdgeS002G030082F00LogY ^ 2)) = q11EdgeS002G030082F00LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G030082F00LogY ^ 2) 4 q11EdgeS002G030082F00LogP4 q11EdgeS002G030082F00LogP5 q11EdgeS002G030082F00LogP4_exact hBridge19
theorem q11EdgeS002G030082F00LogP6_exact : (q11EdgeS002G030082F00LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G030082F00LogP6 := by
  have hBridge1 : q11EdgeS002G030082F00LogP6 = N3.frac (95322339882938609910002700084107963224564279736841107957892390691417027413655314383327524758091275630970755216560243558125441) (4132269319646760365363817295647506591594853600960770360409351373882195748085494599682682534631140657485198920227746447691822893031311386962890625) := rfl
  have hBridge2 : q11EdgeS002G030082F00LogP5 = N3.frac (141035652471162667689319062217781300182944560988730130165314315974076319546032893524473242066137520667201) (3262049264996908032573325081353939417864287883517722131836393066227430183188823376046307234491903608136719590548837890625) := rfl
  have hBridge3 : q11EdgeS002G030082F00LogY = N3.frac (25997578079) (1125509205855) := rfl
  have hInt4 : (1125509205855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1125509205855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1266770972464352766281025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (25997578079 : Int) * (25997578079 : Int) * (1266770972464352766281025 : Int) = (675874065973701330241 : Int) * 1125509205855 * 1125509205855 := rfl
  have hBridge8 : (q11EdgeS002G030082F00LogY * q11EdgeS002G030082F00LogY) = N3.frac (675874065973701330241) (1266770972464352766281025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G030082F00LogY ^ 2) = (q11EdgeS002G030082F00LogY * q11EdgeS002G030082F00LogY) := pow_two q11EdgeS002G030082F00LogY
  have hBridge10 : (q11EdgeS002G030082F00LogY ^ 2) = N3.frac (675874065973701330241) (1266770972464352766281025) := hBridge9.trans hBridge8
  have hInt11 : (3262049264996908032573325081353939417864287883517722131836393066227430183188823376046307234491903608136719590548837890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1266770972464352766281025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4132269319646760365363817295647506591594853600960770360409351373882195748085494599682682534631140657485198920227746447691822893031311386962890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (141035652471162667689319062217781300182944560988730130165314315974076319546032893524473242066137520667201 : Int) * (675874065973701330241 : Int) * (4132269319646760365363817295647506591594853600960770360409351373882195748085494599682682534631140657485198920227746447691822893031311386962890625 : Int) = (95322339882938609910002700084107963224564279736841107957892390691417027413655314383327524758091275630970755216560243558125441 : Int) * 3262049264996908032573325081353939417864287883517722131836393066227430183188823376046307234491903608136719590548837890625 * 1266770972464352766281025 := rfl
  have hBridge15 : (q11EdgeS002G030082F00LogP5 * (q11EdgeS002G030082F00LogY ^ 2)) = N3.frac (95322339882938609910002700084107963224564279736841107957892390691417027413655314383327524758091275630970755216560243558125441) (4132269319646760365363817295647506591594853600960770360409351373882195748085494599682682534631140657485198920227746447691822893031311386962890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4132269319646760365363817295647506591594853600960770360409351373882195748085494599682682534631140657485198920227746447691822893031311386962890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4132269319646760365363817295647506591594853600960770360409351373882195748085494599682682534631140657485198920227746447691822893031311386962890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (95322339882938609910002700084107963224564279736841107957892390691417027413655314383327524758091275630970755216560243558125441 : Int) * 4132269319646760365363817295647506591594853600960770360409351373882195748085494599682682534631140657485198920227746447691822893031311386962890625 = (95322339882938609910002700084107963224564279736841107957892390691417027413655314383327524758091275630970755216560243558125441 : Int) * 4132269319646760365363817295647506591594853600960770360409351373882195748085494599682682534631140657485198920227746447691822893031311386962890625 := rfl
  have hBridge19 : (q11EdgeS002G030082F00LogP5 * (q11EdgeS002G030082F00LogY ^ 2)) = q11EdgeS002G030082F00LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G030082F00LogY ^ 2) 5 q11EdgeS002G030082F00LogP5 q11EdgeS002G030082F00LogP6 q11EdgeS002G030082F00LogP5_exact hBridge19
def q11EdgeS002G030082F00LogPositive : QI := ⟨((2337173336707 : Rat) / 1099511627776), ((2337173336709 : Rat) / 1099511627776)⟩
theorem q11EdgeS002G030082F00LogPositive_exact : logPos q11EdgeS002G030082F00LogArgument q11EdgeS002G030082F00LogK = q11EdgeS002G030082F00LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G030082F00LogArgument q11EdgeS002G030082F00LogK q11EdgeS002G030082F00LogDown q11EdgeS002G030082F00LogUp q11EdgeS002G030082F00LogY q11EdgeS002G030082F00LogH0 q11EdgeS002G030082F00LogP6 q11EdgeS002G030082F00LogPositive
    q11EdgeS002G030082F00LogDown_exact q11EdgeS002G030082F00LogUp_exact q11EdgeS002G030082F00LogY_exact q11EdgeS002G030082F00LogH0_exact q11EdgeS002G030082F00LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G030082F00LogDown = N3.frac (575753391967) (549755813888) := rfl
  have hBridge5 : q11EdgeS002G030082F00LogUp = N3.frac (1151506783935) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G030082F00LogY = N3.frac (25997578079) (1125509205855) := rfl
  have hBridge7 : q11EdgeS002G030082F00LogH0 = N3.frac (7612802391373590472960746803593434968519676574439983768374284966503917062365458007052530190273142798657163105896593650204) (7611448284992785409337758523159191975016671728208018307618250487864003760773921210774716880481108418985679044613955078125) := rfl
  have hBridge8 : q11EdgeS002G030082F00LogP6 = N3.frac (95322339882938609910002700084107963224564279736841107957892390691417027413655314383327524758091275630970755216560243558125441) (4132269319646760365363817295647506591594853600960770360409351373882195748085494599682682534631140657485198920227746447691822893031311386962890625) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (575753391967 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 575753391966 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G030082F00LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (1125509205855 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1125509205854 rfl
  have hInt15 : (0 : Int) * 1125509205855 ≤ (25997578079 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 25997578079 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS002G030082F00LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (1125509205855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (7611448284992785409337758523159191975016671728208018307618250487864003760773921210774716880481108418985679044613955078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8566755114648631620468171696866659785544503197200637087650718203100281188029389462133391665462755286982726226121367695031113232421875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (25997578079 : Int) * (7612802391373590472960746803593434968519676574439983768374284966503917062365458007052530190273142798657163105896593650204 : Int) * (8566755114648631620468171696866659785544503197200637087650718203100281188029389462133391665462755286982726226121367695031113232421875 : Int) = (197914424569732834379367553328570003365899198791830733717803124312481483488186306970943886276130756244806174198184838721314104278116 : Int) * 1125509205855 * 7611448284992785409337758523159191975016671728208018307618250487864003760773921210774716880481108418985679044613955078125 := rfl
  have hBridge21 : (q11EdgeS002G030082F00LogY * q11EdgeS002G030082F00LogH0) = N3.frac (197914424569732834379367553328570003365899198791830733717803124312481483488186306970943886276130756244806174198184838721314104278116) (8566755114648631620468171696866659785544503197200637087650718203100281188029389462133391665462755286982726226121367695031113232421875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (8566755114648631620468171696866659785544503197200637087650718203100281188029389462133391665462755286982726226121367695031113232421875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (8566755114648631620468171696866659785544503197200637087650718203100281188029389462133391665462755286982726226121367695031113232421875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (197914424569732834379367553328570003365899198791830733717803124312481483488186306970943886276130756244806174198184838721314104278116 : Int) * (8566755114648631620468171696866659785544503197200637087650718203100281188029389462133391665462755286982726226121367695031113232421875 : Int) = (395828849139465668758735106657140006731798397583661467435606248624962966976372613941887772552261512489612348396369677442628208556232 : Int) * 1 * 8566755114648631620468171696866659785544503197200637087650718203100281188029389462133391665462755286982726226121367695031113232421875 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS002G030082F00LogY * q11EdgeS002G030082F00LogH0)) = N3.frac (395828849139465668758735106657140006731798397583661467435606248624962966976372613941887772552261512489612348396369677442628208556232) (8566755114648631620468171696866659785544503197200637087650718203100281188029389462133391665462755286982726226121367695031113232421875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (1125509205855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (4132269319646760365363817295647506591594853600960770360409351373882195748085494599682682534631140657485198920227746447691822893031311386962890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (4650907160334606407944119652575538891916801494322343713353351197533803324751362663533747154548773656758968798122234400077920882112979892789821627698974609375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (25997578079 : Int) * (95322339882938609910002700084107963224564279736841107957892390691417027413655314383327524758091275630970755216560243558125441 : Int) * (4650907160334606407944119652575538891916801494322343713353351197533803324751362663533747154548773656758968798122234400077920882112979892789821627698974609375 : Int) = (2478149973779672231099018358537416640996270473212924276952175671280086965336587466473849060728283525224872199308121485709622927273807839 : Int) * 1125509205855 * 4132269319646760365363817295647506591594853600960770360409351373882195748085494599682682534631140657485198920227746447691822893031311386962890625 := rfl
  have hBridge31 : (q11EdgeS002G030082F00LogY * q11EdgeS002G030082F00LogP6) = N3.frac (2478149973779672231099018358537416640996270473212924276952175671280086965336587466473849060728283525224872199308121485709622927273807839) (4650907160334606407944119652575538891916801494322343713353351197533803324751362663533747154548773656758968798122234400077920882112979892789821627698974609375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (1125509205855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1125509205855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1266770972464352766281025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (25997578079 : Int) * (25997578079 : Int) * (1266770972464352766281025 : Int) = (675874065973701330241 : Int) * 1125509205855 * 1125509205855 := rfl
  have hBridge36 : (q11EdgeS002G030082F00LogY * q11EdgeS002G030082F00LogY) = N3.frac (675874065973701330241) (1266770972464352766281025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS002G030082F00LogY ^ 2) = (q11EdgeS002G030082F00LogY * q11EdgeS002G030082F00LogY) := pow_two q11EdgeS002G030082F00LogY
  have hBridge38 : (q11EdgeS002G030082F00LogY ^ 2) = N3.frac (675874065973701330241) (1266770972464352766281025) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1266770972464352766281025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1266770972464352766281025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 1266770972464352766281025 - (675874065973701330241 : Int) * 1) * (1266770972464352766281025 : Int) = (1266095098398379064950784 : Int) * 1 * 1266770972464352766281025 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS002G030082F00LogY ^ 2)) = N3.frac (1266095098398379064950784) (1266770972464352766281025) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (4650907160334606407944119652575538891916801494322343713353351197533803324751362663533747154548773656758968798122234400077920882112979892789821627698974609375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (1266770972464352766281025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (4648425711358232733993692956797521984201086532411307476029934058923067438861162279334456173107978320979957624962660016847222259703649175042051276800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (1266095098398379064950784 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (2478149973779672231099018358537416640996270473212924276952175671280086965336587466473849060728283525224872199308121485709622927273807839 : Int) * 1266770972464352766281025 * (4648425711358232733993692956797521984201086532411307476029934058923067438861162279334456173107978320979957624962660016847222259703649175042051276800000000000 : Int) = (2478149973779672231099018358537416640996270473212924276952175671280086965336587466473849060728283525224872199308121485709622927273807839 : Int) * 4650907160334606407944119652575538891916801494322343713353351197533803324751362663533747154548773656758968798122234400077920882112979892789821627698974609375 * (1266095098398379064950784 : Int) := rfl
  have hBridge49 : ((q11EdgeS002G030082F00LogY * q11EdgeS002G030082F00LogP6) / ((1 : Rat) - (q11EdgeS002G030082F00LogY ^ 2))) = N3.frac (2478149973779672231099018358537416640996270473212924276952175671280086965336587466473849060728283525224872199308121485709622927273807839) (4648425711358232733993692956797521984201086532411307476029934058923067438861162279334456173107978320979957624962660016847222259703649175042051276800000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (4648425711358232733993692956797521984201086532411307476029934058923067438861162279334456173107978320979957624962660016847222259703649175042051276800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (2324212855679116366996846478398760992100543266205653738014967029461533719430581139667228086553989160489978812481330008423611129851824587521025638400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (2478149973779672231099018358537416640996270473212924276952175671280086965336587466473849060728283525224872199308121485709622927273807839 : Int) * (2324212855679116366996846478398760992100543266205653738014967029461533719430581139667228086553989160489978812481330008423611129851824587521025638400000000000 : Int) = (2478149973779672231099018358537416640996270473212924276952175671280086965336587466473849060728283525224872199308121485709622927273807839 : Int) * 1 * 4648425711358232733993692956797521984201086532411307476029934058923067438861162279334456173107978320979957624962660016847222259703649175042051276800000000000 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS002G030082F00LogY * q11EdgeS002G030082F00LogP6) / ((1 : Rat) - (q11EdgeS002G030082F00LogY ^ 2)))) = N3.frac (2478149973779672231099018358537416640996270473212924276952175671280086965336587466473849060728283525224872199308121485709622927273807839) (2324212855679116366996846478398760992100543266205653738014967029461533719430581139667228086553989160489978812481330008423611129851824587521025638400000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge60 : (q11EdgeS002G030082F00LogK : Rat) = (3 : Rat) := by simp only [q11EdgeS002G030082F00LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS002G030082F00LogK : Rat) = N3.frac (3) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (3 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS002G030082F00LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((1151506783935 : Int) * 549755813888 - (575753391967 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge70 : (q11EdgeS002G030082F00LogUp - q11EdgeS002G030082F00LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1151506783934 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (575753391967 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 549755813888 * (1151506783934 : Int) = (1 : Int) * 1099511627776 * (575753391967 : Int) := rfl
  have hBridge76 : ((q11EdgeS002G030082F00LogUp - q11EdgeS002G030082F00LogDown) / q11EdgeS002G030082F00LogDown) = N3.frac (1) (1151506783934) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (8566755114648631620468171696866659785544503197200637087650718203100281188029389462133391665462755286982726226121367695031113232421875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (2324212855679116366996846478398760992100543266205653738014967029461533719430581139667228086553989160489978812481330008423611129851824587521025638400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (16269489989753814568977925348791326944703802863439576166104769206230736036014067977670596605877924123429851687369310058965277908962772112647179468800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((395828849139465668758735106657140006731798397583661467435606248624962966976372613941887772552261512489612348396369677442628208556232 : Int) * 2324212855679116366996846478398760992100543266205653738014967029461533719430581139667228086553989160489978812481330008423611129851824587521025638400000000000 - (2478149973779672231099018358537416640996270473212924276952175671280086965336587466473849060728283525224872199308121485709622927273807839 : Int) * 8566755114648631620468171696866659785544503197200637087650718203100281188029389462133391665462755286982726226121367695031113232421875) * (16269489989753814568977925348791326944703802863439576166104769206230736036014067977670596605877924123429851687369310058965277908962772112647179468800000000000 : Int) = (751735448550223392515830257632895478245207506017635949970435346857932732822905870767965772261078853295236996463017960184221881472098768659497110765248073959 : Int) * 8566755114648631620468171696866659785544503197200637087650718203100281188029389462133391665462755286982726226121367695031113232421875 * 2324212855679116366996846478398760992100543266205653738014967029461533719430581139667228086553989160489978812481330008423611129851824587521025638400000000000 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS002G030082F00LogY * q11EdgeS002G030082F00LogH0)) - ((2 : Rat) * ((q11EdgeS002G030082F00LogY * q11EdgeS002G030082F00LogP6) / ((1 : Rat) - (q11EdgeS002G030082F00LogY ^ 2))))) = N3.frac (751735448550223392515830257632895478245207506017635949970435346857932732822905870767965772261078853295236996463017960184221881472098768659497110765248073959) (16269489989753814568977925348791326944703802863439576166104769206230736036014067977670596605877924123429851687369310058965277908962772112647179468800000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (3 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (2079441541679835928251 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS002G030082F00LogK : Rat) * L2.lo) = N3.frac (2079441541679835928251) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (16269489989753814568977925348791326944703802863439576166104769206230736036014067977670596605877924123429851687369310058965277908962772112647179468800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (158881738181189595400175052234290302194373074838277110997116886779597031601699882594439419979276602767869645384465918544582792079714571412570112000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((751735448550223392515830257632895478245207506017635949970435346857932732822905870767965772261078853295236996463017960184221881472098768659497110765248073959 : Int) * 1000000000000000000000 + (2079441541679835928251 : Int) * 16269489989753814568977925348791326944703802863439576166104769206230736036014067977670596605877924123429851687369310058965277908962772112647179468800000000000) * (158881738181189595400175052234290302194373074838277110997116886779597031601699882594439419979276602767869645384465918544582792079714571412570112000000000000000000000 : Int) = (337726453078013218748185304163825490384752341946087679112484029746538797005392810252584422250698666354172563905161963135466345685205025137033828383534698103394893487 : Int) * 16269489989753814568977925348791326944703802863439576166104769206230736036014067977670596605877924123429851687369310058965277908962772112647179468800000000000 * 1000000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS002G030082F00LogY * q11EdgeS002G030082F00LogH0)) - ((2 : Rat) * ((q11EdgeS002G030082F00LogY * q11EdgeS002G030082F00LogP6) / ((1 : Rat) - (q11EdgeS002G030082F00LogY ^ 2))))) + ((q11EdgeS002G030082F00LogK : Rat) * L2.lo)) = N3.frac (337726453078013218748185304163825490384752341946087679112484029746538797005392810252584422250698666354172563905161963135466345685205025137033828383534698103394893487) (158881738181189595400175052234290302194373074838277110997116886779597031601699882594439419979276602767869645384465918544582792079714571412570112000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (8566755114648631620468171696866659785544503197200637087650718203100281188029389462133391665462755286982726226121367695031113232421875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (2324212855679116366996846478398760992100543266205653738014967029461533719430581139667228086553989160489978812481330008423611129851824587521025638400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (3253897997950762913795585069758265388940760572687915233220953841246147207202813595534119321175584824685970337473862011793055581792554422529435893760000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((395828849139465668758735106657140006731798397583661467435606248624962966976372613941887772552261512489612348396369677442628208556232 : Int) * 2324212855679116366996846478398760992100543266205653738014967029461533719430581139667228086553989160489978812481330008423611129851824587521025638400000000000 + (2478149973779672231099018358537416640996270473212924276952175671280086965336587466473849060728283525224872199308121485709622927273807839 : Int) * 8566755114648631620468171696866659785544503197200637087650718203100281188029389462133391665462755286982726226121367695031113232421875) * (3253897997950762913795585069758265388940760572687915233220953841246147207202813595534119321175584824685970337473862011793055581792554422529435893760000000000 : Int) = (150347089710044678510104871453162177896118752607431956588876626696582734540047266033177397955158215565174176662642785907474018452482493891886366349416276741 : Int) * 8566755114648631620468171696866659785544503197200637087650718203100281188029389462133391665462755286982726226121367695031113232421875 * 2324212855679116366996846478398760992100543266205653738014967029461533719430581139667228086553989160489978812481330008423611129851824587521025638400000000000 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS002G030082F00LogY * q11EdgeS002G030082F00LogH0)) + ((2 : Rat) * ((q11EdgeS002G030082F00LogY * q11EdgeS002G030082F00LogP6) / ((1 : Rat) - (q11EdgeS002G030082F00LogY ^ 2))))) = N3.frac (150347089710044678510104871453162177896118752607431956588876626696582734540047266033177397955158215565174176662642785907474018452482493891886366349416276741) (3253897997950762913795585069758265388940760572687915233220953841246147207202813595534119321175584824685970337473862011793055581792554422529435893760000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (3253897997950762913795585069758265388940760572687915233220953841246147207202813595534119321175584824685970337473862011793055581792554422529435893760000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1151506783934 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (3253897997950762913795585069758265388940760572687915233220953841246147207202813595534119321175584824685970337473862011793055581792554422529435893760000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((150347089710044678510104871453162177896118752607431956588876626696582734540047266033177397955158215565174176662642785907474018452482493891886366349416276741 : Int) * 1151506783934 + (1 : Int) * 3253897997950762913795585069758265388940760572687915233220953841246147207202813595534119321175584824685970337473862011793055581792554422529435893760000000000) * (3253897997950762913795585069758265388940760572687915233220953841246147207202813595534119321175584824685970337473862011793055581792554422529435893760000000000 : Int) = (150347089712870452568364578589755761126604906549320367324329619339794857687815145214821449495129539540295188374410484108417079586072218029030030989416276741 : Int) * 3253897997950762913795585069758265388940760572687915233220953841246147207202813595534119321175584824685970337473862011793055581792554422529435893760000000000 * 1151506783934 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS002G030082F00LogY * q11EdgeS002G030082F00LogH0)) + ((2 : Rat) * ((q11EdgeS002G030082F00LogY * q11EdgeS002G030082F00LogP6) / ((1 : Rat) - (q11EdgeS002G030082F00LogY ^ 2))))) + ((q11EdgeS002G030082F00LogUp - q11EdgeS002G030082F00LogDown) / q11EdgeS002G030082F00LogDown)) = N3.frac (150347089712870452568364578589755761126604906549320367324329619339794857687815145214821449495129539540295188374410484108417079586072218029030030989416276741) (3253897997950762913795585069758265388940760572687915233220953841246147207202813595534119321175584824685970337473862011793055581792554422529435893760000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (3 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (1039720770839917964127 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS002G030082F00LogK : Rat) * L2.hi) = N3.frac (1039720770839917964127) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (3253897997950762913795585069758265388940760572687915233220953841246147207202813595534119321175584824685970337473862011793055581792554422529435893760000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (158881738181189595400175052234290302194373074838277110997116886779597031601699882594439419979276602767869645384465918544582792079714571412570112000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((150347089712870452568364578589755761126604906549320367324329619339794857687815145214821449495129539540295188374410484108417079586072218029030030989416276741 : Int) * 500000000000000000000 + (1039720770839917964127 : Int) * 3253897997950762913795585069758265388940760572687915233220953841246147207202813595534119321175584824685970337473862011793055581792554422529435893760000000000) * (158881738181189595400175052234290302194373074838277110997116886779597031601699882594439419979276602767869645384465918544582792079714571412570112000000000000000000000 : Int) = (337726453078151195997939221207625732289974517754440607505895398481220049779948319656147251189396039873110559366359895095702215524271140875925907269362057733120885073 : Int) * 3253897997950762913795585069758265388940760572687915233220953841246147207202813595534119321175584824685970337473862011793055581792554422529435893760000000000 * 500000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS002G030082F00LogY * q11EdgeS002G030082F00LogH0)) + ((2 : Rat) * ((q11EdgeS002G030082F00LogY * q11EdgeS002G030082F00LogP6) / ((1 : Rat) - (q11EdgeS002G030082F00LogY ^ 2))))) + ((q11EdgeS002G030082F00LogUp - q11EdgeS002G030082F00LogDown) / q11EdgeS002G030082F00LogDown)) + ((q11EdgeS002G030082F00LogK : Rat) * L2.hi)) = N3.frac (337726453078151195997939221207625732289974517754440607505895398481220049779948319656147251189396039873110559366359895095702215524271140875925907269362057733120885073) (158881738181189595400175052234290302194373074838277110997116886779597031601699882594439419979276602767869645384465918544582792079714571412570112000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (158881738181189595400175052234290302194373074838277110997116886779597031601699882594439419979276602767869645384465918544582792079714571412570112000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (2337173336707 : Int) * 158881738181189595400175052234290302194373074838277110997116886779597031601699882594439419979276602767869645384465918544582792079714571412570112000000000000000000000 ≤ (337726453078013218748185304163825490384752341946087679112484029746538797005392810252584422250698666354172563905161963135466345685205025137033828383534698103394893487 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 82351637843959064935154406426200623995487783549392417854147359918843834650068582586585713271308195730960666032073237045174472230139120736565564240459289617510694912 rfl
  have hInt114 : (337726453078013218748185304163825490384752341946087679112484029746538797005392810252584422250698666354172563905161963135466345685205025137033828383534698103394893487 : Int) * 1099511627776 < ((2337173336707 : Int)+1) * 158881738181189595400175052234290302194373074838277110997116886779597031601699882594439419979276602767869645384465918544582792079714571412570112000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 76530100337230530465020645808089678198885291288884693142969526860753196951631300007853706707968407036908979352392681499408319849575450676004547759540710382489305087 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS002G030082F00LogY * q11EdgeS002G030082F00LogH0)) - ((2 : Rat) * ((q11EdgeS002G030082F00LogY * q11EdgeS002G030082F00LogP6) / ((1 : Rat) - (q11EdgeS002G030082F00LogY ^ 2))))) + ((q11EdgeS002G030082F00LogK : Rat) * L2.lo))) = N3.frac (2337173336707) 1099511627776 := root129_rdn_cert (2337173336707 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (158881738181189595400175052234290302194373074838277110997116886779597031601699882594439419979276602767869645384465918544582792079714571412570112000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((2337173336709 : Int)-1) * 158881738181189595400175052234290302194373074838277110997116886779597031601699882594439419979276602767869645384465918544582792079714571412570112000000000000000000000 < (337726453078151195997939221207625732289974517754440607505895398481220049779948319656147251189396039873110559366359895095702215524271140875925907269362057733120885073 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 75177490135754493795853220385312359775691624047217857910568175801691302228609640266733968155424145319329037171443070155439751905267195872636095236632935196050587647 rfl
  have hInt118 : (337726453078151195997939221207625732289974517754440607505895398481220049779948319656147251189396039873110559366359895095702215524271140875925907269362057733120885073 : Int) * 1099511627776 ≤ (2337173336709 : Int) * 158881738181189595400175052234290302194373074838277110997116886779597031601699882594439419979276602767869645384465918544582792079714571412570112000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 83704248045435101604321831848977942418681450791059253086548710977905729373090242327705451823852457448540608213022848389143040174447375539934016763367064803949412352 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS002G030082F00LogY * q11EdgeS002G030082F00LogH0)) + ((2 : Rat) * ((q11EdgeS002G030082F00LogY * q11EdgeS002G030082F00LogP6) / ((1 : Rat) - (q11EdgeS002G030082F00LogY ^ 2))))) + ((q11EdgeS002G030082F00LogUp - q11EdgeS002G030082F00LogDown) / q11EdgeS002G030082F00LogDown)) + ((q11EdgeS002G030082F00LogK : Rat) * L2.hi))) = N3.frac (2337173336709) 1099511627776 := root129_rup_cert (2337173336709 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS002G030082F00LogPositive.lo = N3.frac (2337173336707) (1099511627776) := rfl
  have hBridge121 : q11EdgeS002G030082F00LogPositive.hi = N3.frac (2337173336709) (1099511627776) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (2337173336707 : Int) * 1099511627776 = (2337173336707 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS002G030082F00LogY * q11EdgeS002G030082F00LogH0)) - ((2 : Rat) * ((q11EdgeS002G030082F00LogY * q11EdgeS002G030082F00LogP6) / ((1 : Rat) - (q11EdgeS002G030082F00LogY ^ 2))))) + ((q11EdgeS002G030082F00LogK : Rat) * L2.lo))) = q11EdgeS002G030082F00LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (2337173336709 : Int) * 1099511627776 = (2337173336709 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS002G030082F00LogY * q11EdgeS002G030082F00LogH0)) + ((2 : Rat) * ((q11EdgeS002G030082F00LogY * q11EdgeS002G030082F00LogP6) / ((1 : Rat) - (q11EdgeS002G030082F00LogY ^ 2))))) + ((q11EdgeS002G030082F00LogUp - q11EdgeS002G030082F00LogDown) / q11EdgeS002G030082F00LogDown)) + ((q11EdgeS002G030082F00LogK : Rat) * L2.hi))) = q11EdgeS002G030082F00LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS002G030082F00LogValue : QI := ⟨((2337173336707 : Rat) / 1099511627776), ((2337173336709 : Rat) / 1099511627776)⟩
theorem q11EdgeS002G030082F00LogValue_exact : logI q11EdgeS002G030082F00LogArgument = q11EdgeS002G030082F00LogValue := by
  refine q11LogI082_exact q11EdgeS002G030082F00LogArgument q11EdgeS002G030082F00LogK q11EdgeS002G030082F00LogPositive q11EdgeS002G030082F00LogValue q11EdgeS002G030082F00LogK_exact q11EdgeS002G030082F00LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G030082F00LogArgument = N3.frac (830048065405409718750203137097263825795561) (99071007685206487618886951142414025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (99071007685206487618886951142414025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 99071007685206487618886951142414024999999 rfl
  have hInt7 : (0 : Int) * 99071007685206487618886951142414025000000 < (830048065405409718750203137097263825795561 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 830048065405409718750203137097263825795560 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G030082F00LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G030082F00LogPositive.lo = N3.frac (2337173336707) (1099511627776) := rfl
  have hBridge10 : q11EdgeS002G030082F00LogPositive.hi = N3.frac (2337173336709) (1099511627776) := rfl
  have hBridge11 : q11EdgeS002G030082F00LogValue.lo = N3.frac (2337173336707) (1099511627776) := rfl
  have hBridge12 : q11EdgeS002G030082F00LogValue.hi = N3.frac (2337173336709) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (2337173336707 : Int) * 1099511627776 = (2337173336707 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS002G030082F00LogPositive.lo = q11EdgeS002G030082F00LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2337173336709 : Int) * 1099511627776 = (2337173336709 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS002G030082F00LogPositive.hi = q11EdgeS002G030082F00LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G030082F00AtanMagnitude : Rat := ((129862709200115287083 : Rat) / 8685228612500000000)
def q11EdgeS002G030082F00AtanReduced : Rat := ((8685228612500000000 : Rat) / 129862709200115287083)
def q11EdgeS002G030082F00AtanRatio : Rat := ((8685228612500000000 : Rat) / 129862709200115287083)
def q11EdgeS002G030082F00AtanDown : Rat := ((9191928449 : Rat) / 137438953472)
def q11EdgeS002G030082F00AtanUp : Rat := ((73535427593 : Rat) / 1099511627776)
def q11EdgeS002G030082F00AtanIndex : Nat := 0
theorem q11EdgeS002G030082F00AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G030082F00AtanArgument = q11EdgeS002G030082F00AtanMagnitude := by
  have hBridge1 : q11EdgeS002G030082F00AtanArgument = N3.frac (129862709200115287083) (8685228612500000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (8685228612500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8685228612499999999 rfl
  have hInt5 : (0 : Int) * 8685228612500000000 ≤ (129862709200115287083 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 129862709200115287083 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G030082F00AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G030082F00AtanMagnitude = N3.frac (129862709200115287083) (8685228612500000000) := rfl
  have hInt8 : (8685228612500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (8685228612500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (129862709200115287083 : Int) * 8685228612500000000 = (129862709200115287083 : Int) * 8685228612500000000 := rfl
  have hBridge11 : q11EdgeS002G030082F00AtanArgument = q11EdgeS002G030082F00AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G030082F00AtanReduced_exact : q11AtanPArg082 q11EdgeS002G030082F00AtanMagnitude = q11EdgeS002G030082F00AtanReduced := by
  have hBridge1 : q11EdgeS002G030082F00AtanMagnitude = N3.frac (129862709200115287083) (8685228612500000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (8685228612500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8685228612499999999 rfl
  have hInt5 : (1 : Int) * 8685228612500000000 < (129862709200115287083 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 121177480587615287082 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G030082F00AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (8685228612500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (129862709200115287083 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (129862709200115287083 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 8685228612500000000 * (129862709200115287083 : Int) = (8685228612500000000 : Int) * 1 * (129862709200115287083 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G030082F00AtanMagnitude) = N3.frac (8685228612500000000) (129862709200115287083) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G030082F00AtanReduced = N3.frac (8685228612500000000) (129862709200115287083) := rfl
  have hInt14 : (129862709200115287083 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (129862709200115287083 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (8685228612500000000 : Int) * 129862709200115287083 = (8685228612500000000 : Int) * 129862709200115287083 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G030082F00AtanMagnitude) = q11EdgeS002G030082F00AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G030082F00AtanIndex_exact : atIdx q11EdgeS002G030082F00AtanReduced = q11EdgeS002G030082F00AtanIndex := by
  have hBridge1 : q11EdgeS002G030082F00AtanReduced = N3.frac (8685228612500000000) (129862709200115287083) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (129862709200115287083 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 129862709200115287082 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (8685228612500000000 : Int) * 8 < (1 : Int) * 129862709200115287083 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 60380880300115287082 rfl
  have hBridge13 : q11EdgeS002G030082F00AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS002G030082F00AtanIndex]
theorem q11EdgeS002G030082F00AtanRatio_exact : (q11EdgeS002G030082F00AtanReduced - (q11EdgeS002G030082F00AtanIndex : Rat) / 4) / (1 + q11EdgeS002G030082F00AtanReduced * ((q11EdgeS002G030082F00AtanIndex : Rat) / 4)) = q11EdgeS002G030082F00AtanRatio := by
  have hBridge1 : q11EdgeS002G030082F00AtanReduced = N3.frac (8685228612500000000) (129862709200115287083) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS002G030082F00AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS002G030082F00AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS002G030082F00AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G030082F00AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (129862709200115287083 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (129862709200115287083 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((8685228612500000000 : Int) * 1 - (0 : Int) * 129862709200115287083) * (129862709200115287083 : Int) = (8685228612500000000 : Int) * 129862709200115287083 * 1 := rfl
  have hBridge16 : (q11EdgeS002G030082F00AtanReduced - ((q11EdgeS002G030082F00AtanIndex : Rat) / (4 : Rat))) = N3.frac (8685228612500000000) (129862709200115287083) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (129862709200115287083 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (8685228612500000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 129862709200115287083 * 1 := rfl
  have hBridge22 : (q11EdgeS002G030082F00AtanReduced * ((q11EdgeS002G030082F00AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G030082F00AtanReduced * ((q11EdgeS002G030082F00AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (129862709200115287083 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (129862709200115287083 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (8685228612500000000 : Int) * 1 * (129862709200115287083 : Int) = (8685228612500000000 : Int) * 129862709200115287083 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G030082F00AtanReduced - ((q11EdgeS002G030082F00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G030082F00AtanReduced * ((q11EdgeS002G030082F00AtanIndex : Rat) / (4 : Rat))))) = N3.frac (8685228612500000000) (129862709200115287083) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G030082F00AtanRatio = N3.frac (8685228612500000000) (129862709200115287083) := rfl
  have hInt35 : (129862709200115287083 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (129862709200115287083 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (8685228612500000000 : Int) * 129862709200115287083 = (8685228612500000000 : Int) * 129862709200115287083 := rfl
  have hBridge38 : ((q11EdgeS002G030082F00AtanReduced - ((q11EdgeS002G030082F00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G030082F00AtanReduced * ((q11EdgeS002G030082F00AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G030082F00AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G030082F00AtanDown_exact : rdn q11EdgeS002G030082F00AtanRatio = q11EdgeS002G030082F00AtanDown := by
  have hBridge1 : q11EdgeS002G030082F00AtanRatio = N3.frac (8685228612500000000) (129862709200115287083) := rfl
  have hInt2 : 0 < (129862709200115287083 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (73535427592 : Int) * 129862709200115287083 ≤ (8685228612500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 50535009455760605864 rfl
  have hInt4 : (8685228612500000000 : Int) * 1099511627776 < ((73535427592 : Int)+1) * 129862709200115287083 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 79327699744354681218 rfl
  have hBridge5 : (rdn q11EdgeS002G030082F00AtanRatio) = N3.frac (73535427592) 1099511627776 := root129_rdn_cert (73535427592 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G030082F00AtanDown = N3.frac (9191928449) (137438953472) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (73535427592 : Int) * 137438953472 = (9191928449 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G030082F00AtanRatio) = q11EdgeS002G030082F00AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G030082F00AtanUp_exact : rup q11EdgeS002G030082F00AtanRatio = q11EdgeS002G030082F00AtanUp := by
  have hBridge1 : q11EdgeS002G030082F00AtanRatio = N3.frac (8685228612500000000) (129862709200115287083) := rfl
  have hInt2 : 0 < (129862709200115287083 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((73535427593 : Int)-1) * 129862709200115287083 < (8685228612500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 50535009455760605863 rfl
  have hInt4 : (8685228612500000000 : Int) * 1099511627776 ≤ (73535427593 : Int) * 129862709200115287083 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 79327699744354681219 rfl
  have hBridge5 : (rup q11EdgeS002G030082F00AtanRatio) = N3.frac (73535427593) 1099511627776 := root129_rup_cert (73535427593 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G030082F00AtanUp = N3.frac (73535427593) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (73535427593 : Int) * 1099511627776 = (73535427593 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G030082F00AtanRatio) = q11EdgeS002G030082F00AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G030082F00AtanH0 : Rat := ((756419430001105043118569247751076865461524009797824113539773511530694787052978623437125355962661459930950728607087 : Rat) / (315 * 2 ^ 370))
def q11EdgeS002G030082F00AtanH1 : Rat := ((13332286091733530793455516516394425106279524661569254600975890008310483845209699839287862673 : Rat) / (315 * 2 ^ 296))
def q11EdgeS002G030082F00AtanH2 : Rat := ((423267220795755770468389043050657077027666942281444019744879644823407 : Rat) / (315 * 2 ^ 222))
def q11EdgeS002G030082F00AtanH3 : Rat := ((3200176192964765722356629685491344036058545949 : Rat) / (63 * 2 ^ 148))
def q11EdgeS002G030082F00AtanH4 : Rat := ((18820336482614597226565 : Rat) / (9 * 2 ^ 74))
def q11EdgeS002G030082F00AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G030082F00AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G030082F00AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G030082F00AtanP1 : Rat := ((84491548611535545601 : Rat) / (1 * 2 ^ 74))
def q11EdgeS002G030082F00AtanP2 : Rat := ((7138821786775474183681884229512750451201 : Rat) / (1 * 2 ^ 148))
def q11EdgeS002G030082F00AtanP3 : Rat := ((603170108026429018537364029511710734674468302709362460716801 : Rat) / (1 * 2 ^ 222))
def q11EdgeS002G030082F00AtanP4 : Rat := ((50962776503340173790498961871907978892658992720886151021002105043264829082342401 : Rat) / (1 * 2 ^ 296))
def q11EdgeS002G030082F00AtanP5 : Rat := ((4305923908310787788460241158825425768553426278095811758732448239197457900524999889731020350631328001 : Rat) / (1 * 2 ^ 370))
def q11EdgeS002G030082F00AtanP6 : Rat := ((363814179216614051931730220452635833702511950623637915305160068789106605820296424952987004951468047357999041894723673601 : Rat) / (1 * 2 ^ 444))
theorem q11EdgeS002G030082F00AtanH6_exact : hsum (-q11EdgeS002G030082F00AtanDown ^ 2) 6 0 = q11EdgeS002G030082F00AtanH6 := by
  have hBridge1 : q11EdgeS002G030082F00AtanDown = N3.frac (9191928449) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (9191928449 : Int) * (9191928449 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (84491548611535545601 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS002G030082F00AtanDown * q11EdgeS002G030082F00AtanDown) = N3.frac (84491548611535545601) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G030082F00AtanDown ^ 2) = (q11EdgeS002G030082F00AtanDown * q11EdgeS002G030082F00AtanDown) := pow_two q11EdgeS002G030082F00AtanDown
  have hBridge8 : (q11EdgeS002G030082F00AtanDown ^ 2) = N3.frac (84491548611535545601) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G030082F00AtanDown ^ 2)) = N3.frac (-84491548611535545601) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (84491548611535545601) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G030082F00AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G030082F00AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G030082F00AtanH5_exact : hsum (-q11EdgeS002G030082F00AtanDown ^ 2) 5 1 = q11EdgeS002G030082F00AtanH5 := by
  have hBridge1 : q11EdgeS002G030082F00AtanDown = N3.frac (9191928449) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (9191928449 : Int) * (9191928449 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (84491548611535545601 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS002G030082F00AtanDown * q11EdgeS002G030082F00AtanDown) = N3.frac (84491548611535545601) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G030082F00AtanDown ^ 2) = (q11EdgeS002G030082F00AtanDown * q11EdgeS002G030082F00AtanDown) := pow_two q11EdgeS002G030082F00AtanDown
  have hBridge8 : (q11EdgeS002G030082F00AtanDown ^ 2) = N3.frac (84491548611535545601) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G030082F00AtanDown ^ 2)) = N3.frac (-84491548611535545601) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (84491548611535545601) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G030082F00AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G030082F00AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-84491548611535545601 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G030082F00AtanDown ^ 2)) * q11EdgeS002G030082F00AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G030082F00AtanDown ^ 2)) * q11EdgeS002G030082F00AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G030082F00AtanDown ^ 2)) * q11EdgeS002G030082F00AtanH6)) = q11EdgeS002G030082F00AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G030082F00AtanDown ^ 2) 5 0 q11EdgeS002G030082F00AtanH6 q11EdgeS002G030082F00AtanH5 q11EdgeS002G030082F00AtanH6_exact hBridge33
private theorem root158SharedFracBridge_1ff6541bc48bbaf8 : q11EdgeS002G030082F00AtanH4 = N3.frac (18820336482614597226565) (((9 * 2 ^ 74 : Nat) : Int)) := by simp only [q11EdgeS002G030082F00AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G030082F00AtanH4_exact : hsum (-q11EdgeS002G030082F00AtanDown ^ 2) 4 2 = q11EdgeS002G030082F00AtanH4 := by
  have hBridge1 : q11EdgeS002G030082F00AtanDown = N3.frac (9191928449) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (9191928449 : Int) * (9191928449 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (84491548611535545601 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS002G030082F00AtanDown * q11EdgeS002G030082F00AtanDown) = N3.frac (84491548611535545601) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G030082F00AtanDown ^ 2) = (q11EdgeS002G030082F00AtanDown * q11EdgeS002G030082F00AtanDown) := pow_two q11EdgeS002G030082F00AtanDown
  have hBridge8 : (q11EdgeS002G030082F00AtanDown ^ 2) = N3.frac (84491548611535545601) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G030082F00AtanDown ^ 2)) = N3.frac (-84491548611535545601) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (84491548611535545601) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G030082F00AtanH4 = N3.frac (18820336482614597226565) (((9 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_1ff6541bc48bbaf8
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G030082F00AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt23 : (-84491548611535545601 : Int) * (1 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (-7681049873775958691 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G030082F00AtanDown ^ 2)) * q11EdgeS002G030082F00AtanH5) = N3.frac (-7681049873775958691) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt27 : (((9 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt28 : ((1 : Int) * ((1 * 2 ^ 74 : Nat) : Int) + (-7681049873775958691 : Int) * 9) * (((9 * 2 ^ 74 : Nat) : Int) : Int) = (18820336482614597226565 : Int) * 9 * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G030082F00AtanDown ^ 2)) * q11EdgeS002G030082F00AtanH5)) = N3.frac (18820336482614597226565) (((9 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((9 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt31 : (((9 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt32 : (18820336482614597226565 : Int) * ((9 * 2 ^ 74 : Nat) : Int) = (18820336482614597226565 : Int) * ((9 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G030082F00AtanDown ^ 2)) * q11EdgeS002G030082F00AtanH5)) = q11EdgeS002G030082F00AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G030082F00AtanDown ^ 2) 4 1 q11EdgeS002G030082F00AtanH5 q11EdgeS002G030082F00AtanH4 q11EdgeS002G030082F00AtanH5_exact hBridge33
private theorem root158SharedFracBridge_393ab8dd27fab015 : q11EdgeS002G030082F00AtanH3 = N3.frac (3200176192964765722356629685491344036058545949) (((63 * 2 ^ 148 : Nat) : Int)) := by simp only [q11EdgeS002G030082F00AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G030082F00AtanH3_exact : hsum (-q11EdgeS002G030082F00AtanDown ^ 2) 3 3 = q11EdgeS002G030082F00AtanH3 := by
  have hBridge1 : q11EdgeS002G030082F00AtanDown = N3.frac (9191928449) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (9191928449 : Int) * (9191928449 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (84491548611535545601 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS002G030082F00AtanDown * q11EdgeS002G030082F00AtanDown) = N3.frac (84491548611535545601) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G030082F00AtanDown ^ 2) = (q11EdgeS002G030082F00AtanDown * q11EdgeS002G030082F00AtanDown) := pow_two q11EdgeS002G030082F00AtanDown
  have hBridge8 : (q11EdgeS002G030082F00AtanDown ^ 2) = N3.frac (84491548611535545601) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G030082F00AtanDown ^ 2)) = N3.frac (-84491548611535545601) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (84491548611535545601) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G030082F00AtanH3 = N3.frac (3200176192964765722356629685491344036058545949) (((63 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_393ab8dd27fab015
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G030082F00AtanH4 = N3.frac (18820336482614597226565) (((9 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_1ff6541bc48bbaf8
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((9 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt22 : (((9 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt23 : (-84491548611535545601 : Int) * (18820336482614597226565 : Int) * (((9 * 2 ^ 148 : Nat) : Int) : Int) = (-1590159374806287146359106538574288686090565 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((9 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G030082F00AtanDown ^ 2)) * q11EdgeS002G030082F00AtanH4) = N3.frac (-1590159374806287146359106538574288686090565) (((9 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((9 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt27 : (((63 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt28 : ((1 : Int) * ((9 * 2 ^ 148 : Nat) : Int) + (-1590159374806287146359106538574288686090565 : Int) * 7) * (((63 * 2 ^ 148 : Nat) : Int) : Int) = (3200176192964765722356629685491344036058545949 : Int) * 7 * ((9 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G030082F00AtanDown ^ 2)) * q11EdgeS002G030082F00AtanH4)) = N3.frac (3200176192964765722356629685491344036058545949) (((63 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((63 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt31 : (((63 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt32 : (3200176192964765722356629685491344036058545949 : Int) * ((63 * 2 ^ 148 : Nat) : Int) = (3200176192964765722356629685491344036058545949 : Int) * ((63 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G030082F00AtanDown ^ 2)) * q11EdgeS002G030082F00AtanH4)) = q11EdgeS002G030082F00AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G030082F00AtanDown ^ 2) 3 2 q11EdgeS002G030082F00AtanH4 q11EdgeS002G030082F00AtanH3 q11EdgeS002G030082F00AtanH4_exact hBridge33
private theorem root158SharedFracBridge_091ae5bd11cca420 : q11EdgeS002G030082F00AtanH2 = N3.frac (423267220795755770468389043050657077027666942281444019744879644823407) (((315 * 2 ^ 222 : Nat) : Int)) := by simp only [q11EdgeS002G030082F00AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G030082F00AtanH2_exact : hsum (-q11EdgeS002G030082F00AtanDown ^ 2) 2 4 = q11EdgeS002G030082F00AtanH2 := by
  have hBridge1 : q11EdgeS002G030082F00AtanDown = N3.frac (9191928449) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (9191928449 : Int) * (9191928449 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (84491548611535545601 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS002G030082F00AtanDown * q11EdgeS002G030082F00AtanDown) = N3.frac (84491548611535545601) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G030082F00AtanDown ^ 2) = (q11EdgeS002G030082F00AtanDown * q11EdgeS002G030082F00AtanDown) := pow_two q11EdgeS002G030082F00AtanDown
  have hBridge8 : (q11EdgeS002G030082F00AtanDown ^ 2) = N3.frac (84491548611535545601) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G030082F00AtanDown ^ 2)) = N3.frac (-84491548611535545601) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (84491548611535545601) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G030082F00AtanH2 = N3.frac (423267220795755770468389043050657077027666942281444019744879644823407) (((315 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_091ae5bd11cca420
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G030082F00AtanH3 = N3.frac (3200176192964765722356629685491344036058545949) (((63 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_393ab8dd27fab015
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((63 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt22 : (((63 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt23 : (-84491548611535545601 : Int) * (3200176192964765722356629685491344036058545949 : Int) * (((63 * 2 ^ 222 : Nat) : Int) : Int) = (-270387842373361259523288913980421216423616474713999366500443320349 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((63 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G030082F00AtanDown ^ 2)) * q11EdgeS002G030082F00AtanH3) = N3.frac (-270387842373361259523288913980421216423616474713999366500443320349) (((63 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((63 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt27 : (((315 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt28 : ((1 : Int) * ((63 * 2 ^ 222 : Nat) : Int) + (-270387842373361259523288913980421216423616474713999366500443320349 : Int) * 5) * (((315 * 2 ^ 222 : Nat) : Int) : Int) = (423267220795755770468389043050657077027666942281444019744879644823407 : Int) * 5 * ((63 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G030082F00AtanDown ^ 2)) * q11EdgeS002G030082F00AtanH3)) = N3.frac (423267220795755770468389043050657077027666942281444019744879644823407) (((315 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((315 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt31 : (((315 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt32 : (423267220795755770468389043050657077027666942281444019744879644823407 : Int) * ((315 * 2 ^ 222 : Nat) : Int) = (423267220795755770468389043050657077027666942281444019744879644823407 : Int) * ((315 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G030082F00AtanDown ^ 2)) * q11EdgeS002G030082F00AtanH3)) = q11EdgeS002G030082F00AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G030082F00AtanDown ^ 2) 2 3 q11EdgeS002G030082F00AtanH3 q11EdgeS002G030082F00AtanH2 q11EdgeS002G030082F00AtanH3_exact hBridge33
private theorem root158SharedFracBridge_2f59254e092e75f8 : q11EdgeS002G030082F00AtanH1 = N3.frac (13332286091733530793455516516394425106279524661569254600975890008310483845209699839287862673) (((315 * 2 ^ 296 : Nat) : Int)) := by simp only [q11EdgeS002G030082F00AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G030082F00AtanH1_exact : hsum (-q11EdgeS002G030082F00AtanDown ^ 2) 1 5 = q11EdgeS002G030082F00AtanH1 := by
  have hBridge1 : q11EdgeS002G030082F00AtanDown = N3.frac (9191928449) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (9191928449 : Int) * (9191928449 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (84491548611535545601 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS002G030082F00AtanDown * q11EdgeS002G030082F00AtanDown) = N3.frac (84491548611535545601) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G030082F00AtanDown ^ 2) = (q11EdgeS002G030082F00AtanDown * q11EdgeS002G030082F00AtanDown) := pow_two q11EdgeS002G030082F00AtanDown
  have hBridge8 : (q11EdgeS002G030082F00AtanDown ^ 2) = N3.frac (84491548611535545601) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G030082F00AtanDown ^ 2)) = N3.frac (-84491548611535545601) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (84491548611535545601) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G030082F00AtanH1 = N3.frac (13332286091733530793455516516394425106279524661569254600975890008310483845209699839287862673) (((315 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_2f59254e092e75f8
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G030082F00AtanH2 = N3.frac (423267220795755770468389043050657077027666942281444019744879644823407) (((315 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_091ae5bd11cca420
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((315 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt22 : (((315 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt23 : (-84491548611535545601 : Int) * (423267220795755770468389043050657077027666942281444019744879644823407 : Int) * (((315 * 2 ^ 296 : Nat) : Int) : Int) = (-35762502961534147681158313792119075620736671863452043823781690577643434487197295040682607 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((315 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G030082F00AtanDown ^ 2)) * q11EdgeS002G030082F00AtanH2) = N3.frac (-35762502961534147681158313792119075620736671863452043823781690577643434487197295040682607) (((315 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((315 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt27 : (((315 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt28 : ((1 : Int) * ((315 * 2 ^ 296 : Nat) : Int) + (-35762502961534147681158313792119075620736671863452043823781690577643434487197295040682607 : Int) * 3) * (((315 * 2 ^ 296 : Nat) : Int) : Int) = (13332286091733530793455516516394425106279524661569254600975890008310483845209699839287862673 : Int) * 3 * ((315 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G030082F00AtanDown ^ 2)) * q11EdgeS002G030082F00AtanH2)) = N3.frac (13332286091733530793455516516394425106279524661569254600975890008310483845209699839287862673) (((315 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((315 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt31 : (((315 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt32 : (13332286091733530793455516516394425106279524661569254600975890008310483845209699839287862673 : Int) * ((315 * 2 ^ 296 : Nat) : Int) = (13332286091733530793455516516394425106279524661569254600975890008310483845209699839287862673 : Int) * ((315 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G030082F00AtanDown ^ 2)) * q11EdgeS002G030082F00AtanH2)) = q11EdgeS002G030082F00AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G030082F00AtanDown ^ 2) 1 4 q11EdgeS002G030082F00AtanH2 q11EdgeS002G030082F00AtanH1 q11EdgeS002G030082F00AtanH2_exact hBridge33
private theorem root158SharedFracBridge_af9e32b24fc84c02 : q11EdgeS002G030082F00AtanH0 = N3.frac (756419430001105043118569247751076865461524009797824113539773511530694787052978623437125355962661459930950728607087) (((315 * 2 ^ 370 : Nat) : Int)) := by simp only [q11EdgeS002G030082F00AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G030082F00AtanH0_exact : hsum (-q11EdgeS002G030082F00AtanDown ^ 2) 0 6 = q11EdgeS002G030082F00AtanH0 := by
  have hBridge1 : q11EdgeS002G030082F00AtanDown = N3.frac (9191928449) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (9191928449 : Int) * (9191928449 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (84491548611535545601 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS002G030082F00AtanDown * q11EdgeS002G030082F00AtanDown) = N3.frac (84491548611535545601) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G030082F00AtanDown ^ 2) = (q11EdgeS002G030082F00AtanDown * q11EdgeS002G030082F00AtanDown) := pow_two q11EdgeS002G030082F00AtanDown
  have hBridge8 : (q11EdgeS002G030082F00AtanDown ^ 2) = N3.frac (84491548611535545601) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G030082F00AtanDown ^ 2)) = N3.frac (-84491548611535545601) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (84491548611535545601) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G030082F00AtanH0 = N3.frac (756419430001105043118569247751076865461524009797824113539773511530694787052978623437125355962661459930950728607087) (((315 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_af9e32b24fc84c02
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G030082F00AtanH1 = N3.frac (13332286091733530793455516516394425106279524661569254600975890008310483845209699839287862673) (((315 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_2f59254e092e75f8
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((315 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt22 : (((315 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt23 : (-84491548611535545601 : Int) * (13332286091733530793455516516394425106279524661569254600975890008310483845209699839287862673 : Int) * (((315 * 2 ^ 370 : Nat) : Int) : Int) = (-1126465498422602869461613549291686088776153178043543955570264246734556087989476086525392956329532919030217251473 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((315 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G030082F00AtanDown ^ 2)) * q11EdgeS002G030082F00AtanH1) = N3.frac (-1126465498422602869461613549291686088776153178043543955570264246734556087989476086525392956329532919030217251473) (((315 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((315 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt27 : (((315 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt28 : ((1 : Int) * ((315 * 2 ^ 370 : Nat) : Int) + (-1126465498422602869461613549291686088776153178043543955570264246734556087989476086525392956329532919030217251473 : Int) * 1) * (((315 * 2 ^ 370 : Nat) : Int) : Int) = (756419430001105043118569247751076865461524009797824113539773511530694787052978623437125355962661459930950728607087 : Int) * 1 * ((315 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G030082F00AtanDown ^ 2)) * q11EdgeS002G030082F00AtanH1)) = N3.frac (756419430001105043118569247751076865461524009797824113539773511530694787052978623437125355962661459930950728607087) (((315 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((315 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt31 : (((315 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt32 : (756419430001105043118569247751076865461524009797824113539773511530694787052978623437125355962661459930950728607087 : Int) * ((315 * 2 ^ 370 : Nat) : Int) = (756419430001105043118569247751076865461524009797824113539773511530694787052978623437125355962661459930950728607087 : Int) * ((315 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G030082F00AtanDown ^ 2)) * q11EdgeS002G030082F00AtanH1)) = q11EdgeS002G030082F00AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G030082F00AtanDown ^ 2) 0 5 q11EdgeS002G030082F00AtanH1 q11EdgeS002G030082F00AtanH0 q11EdgeS002G030082F00AtanH1_exact hBridge33
theorem q11EdgeS002G030082F00AtanP0_exact : (q11EdgeS002G030082F00AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G030082F00AtanP0 := by
  have hBridge1 : q11EdgeS002G030082F00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G030082F00AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_c3b52ff78e187c41 : q11EdgeS002G030082F00AtanP1 = N3.frac (84491548611535545601) (((1 * 2 ^ 74 : Nat) : Int)) := by simp only [q11EdgeS002G030082F00AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G030082F00AtanP1_exact : (q11EdgeS002G030082F00AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G030082F00AtanP1 := by
  have hBridge1 : q11EdgeS002G030082F00AtanP1 = N3.frac (84491548611535545601) (((1 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_c3b52ff78e187c41
  have hBridge2 : q11EdgeS002G030082F00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G030082F00AtanDown = N3.frac (9191928449) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (9191928449 : Int) * (9191928449 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (84491548611535545601 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS002G030082F00AtanDown * q11EdgeS002G030082F00AtanDown) = N3.frac (84491548611535545601) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G030082F00AtanDown ^ 2) = (q11EdgeS002G030082F00AtanDown * q11EdgeS002G030082F00AtanDown) := pow_two q11EdgeS002G030082F00AtanDown
  have hBridge10 : (q11EdgeS002G030082F00AtanDown ^ 2) = N3.frac (84491548611535545601) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (84491548611535545601 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (84491548611535545601 : Int) * 1 * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G030082F00AtanP0 * (q11EdgeS002G030082F00AtanDown ^ 2)) = N3.frac (84491548611535545601) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (84491548611535545601 : Int) * ((1 * 2 ^ 74 : Nat) : Int) = (84491548611535545601 : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G030082F00AtanP0 * (q11EdgeS002G030082F00AtanDown ^ 2)) = q11EdgeS002G030082F00AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G030082F00AtanDown ^ 2) 0 q11EdgeS002G030082F00AtanP0 q11EdgeS002G030082F00AtanP1 q11EdgeS002G030082F00AtanP0_exact hBridge19
private theorem root158SharedFracBridge_56a15cd1786a87d6 : q11EdgeS002G030082F00AtanP2 = N3.frac (7138821786775474183681884229512750451201) (((1 * 2 ^ 148 : Nat) : Int)) := by simp only [q11EdgeS002G030082F00AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G030082F00AtanP2_exact : (q11EdgeS002G030082F00AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G030082F00AtanP2 := by
  have hBridge1 : q11EdgeS002G030082F00AtanP2 = N3.frac (7138821786775474183681884229512750451201) (((1 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_56a15cd1786a87d6
  have hBridge2 : q11EdgeS002G030082F00AtanP1 = N3.frac (84491548611535545601) (((1 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_c3b52ff78e187c41
  have hBridge3 : q11EdgeS002G030082F00AtanDown = N3.frac (9191928449) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (9191928449 : Int) * (9191928449 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (84491548611535545601 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS002G030082F00AtanDown * q11EdgeS002G030082F00AtanDown) = N3.frac (84491548611535545601) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G030082F00AtanDown ^ 2) = (q11EdgeS002G030082F00AtanDown * q11EdgeS002G030082F00AtanDown) := pow_two q11EdgeS002G030082F00AtanDown
  have hBridge10 : (q11EdgeS002G030082F00AtanDown ^ 2) = N3.frac (84491548611535545601) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (84491548611535545601 : Int) * (84491548611535545601 : Int) * (((1 * 2 ^ 148 : Nat) : Int) : Int) = (7138821786775474183681884229512750451201 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G030082F00AtanP1 * (q11EdgeS002G030082F00AtanDown ^ 2)) = N3.frac (7138821786775474183681884229512750451201) (((1 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (7138821786775474183681884229512750451201 : Int) * ((1 * 2 ^ 148 : Nat) : Int) = (7138821786775474183681884229512750451201 : Int) * ((1 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G030082F00AtanP1 * (q11EdgeS002G030082F00AtanDown ^ 2)) = q11EdgeS002G030082F00AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G030082F00AtanDown ^ 2) 1 q11EdgeS002G030082F00AtanP1 q11EdgeS002G030082F00AtanP2 q11EdgeS002G030082F00AtanP1_exact hBridge19
private theorem root158SharedFracBridge_2546e580c4d2a847 : q11EdgeS002G030082F00AtanP3 = N3.frac (603170108026429018537364029511710734674468302709362460716801) (((1 * 2 ^ 222 : Nat) : Int)) := by simp only [q11EdgeS002G030082F00AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G030082F00AtanP3_exact : (q11EdgeS002G030082F00AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G030082F00AtanP3 := by
  have hBridge1 : q11EdgeS002G030082F00AtanP3 = N3.frac (603170108026429018537364029511710734674468302709362460716801) (((1 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_2546e580c4d2a847
  have hBridge2 : q11EdgeS002G030082F00AtanP2 = N3.frac (7138821786775474183681884229512750451201) (((1 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_56a15cd1786a87d6
  have hBridge3 : q11EdgeS002G030082F00AtanDown = N3.frac (9191928449) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (9191928449 : Int) * (9191928449 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (84491548611535545601 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS002G030082F00AtanDown * q11EdgeS002G030082F00AtanDown) = N3.frac (84491548611535545601) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G030082F00AtanDown ^ 2) = (q11EdgeS002G030082F00AtanDown * q11EdgeS002G030082F00AtanDown) := pow_two q11EdgeS002G030082F00AtanDown
  have hBridge10 : (q11EdgeS002G030082F00AtanDown ^ 2) = N3.frac (84491548611535545601) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (7138821786775474183681884229512750451201 : Int) * (84491548611535545601 : Int) * (((1 * 2 ^ 222 : Nat) : Int) : Int) = (603170108026429018537364029511710734674468302709362460716801 : Int) * ((1 * 2 ^ 148 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G030082F00AtanP2 * (q11EdgeS002G030082F00AtanDown ^ 2)) = N3.frac (603170108026429018537364029511710734674468302709362460716801) (((1 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (603170108026429018537364029511710734674468302709362460716801 : Int) * ((1 * 2 ^ 222 : Nat) : Int) = (603170108026429018537364029511710734674468302709362460716801 : Int) * ((1 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G030082F00AtanP2 * (q11EdgeS002G030082F00AtanDown ^ 2)) = q11EdgeS002G030082F00AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G030082F00AtanDown ^ 2) 2 q11EdgeS002G030082F00AtanP2 q11EdgeS002G030082F00AtanP3 q11EdgeS002G030082F00AtanP2_exact hBridge19
private theorem root158SharedFracBridge_8693b6aca7e45924 : q11EdgeS002G030082F00AtanP4 = N3.frac (50962776503340173790498961871907978892658992720886151021002105043264829082342401) (((1 * 2 ^ 296 : Nat) : Int)) := by simp only [q11EdgeS002G030082F00AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G030082F00AtanP4_exact : (q11EdgeS002G030082F00AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G030082F00AtanP4 := by
  have hBridge1 : q11EdgeS002G030082F00AtanP4 = N3.frac (50962776503340173790498961871907978892658992720886151021002105043264829082342401) (((1 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_8693b6aca7e45924
  have hBridge2 : q11EdgeS002G030082F00AtanP3 = N3.frac (603170108026429018537364029511710734674468302709362460716801) (((1 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_2546e580c4d2a847
  have hBridge3 : q11EdgeS002G030082F00AtanDown = N3.frac (9191928449) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (9191928449 : Int) * (9191928449 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (84491548611535545601 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS002G030082F00AtanDown * q11EdgeS002G030082F00AtanDown) = N3.frac (84491548611535545601) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G030082F00AtanDown ^ 2) = (q11EdgeS002G030082F00AtanDown * q11EdgeS002G030082F00AtanDown) := pow_two q11EdgeS002G030082F00AtanDown
  have hBridge10 : (q11EdgeS002G030082F00AtanDown ^ 2) = N3.frac (84491548611535545601) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (603170108026429018537364029511710734674468302709362460716801 : Int) * (84491548611535545601 : Int) * (((1 * 2 ^ 296 : Nat) : Int) : Int) = (50962776503340173790498961871907978892658992720886151021002105043264829082342401 : Int) * ((1 * 2 ^ 222 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G030082F00AtanP3 * (q11EdgeS002G030082F00AtanDown ^ 2)) = N3.frac (50962776503340173790498961871907978892658992720886151021002105043264829082342401) (((1 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (50962776503340173790498961871907978892658992720886151021002105043264829082342401 : Int) * ((1 * 2 ^ 296 : Nat) : Int) = (50962776503340173790498961871907978892658992720886151021002105043264829082342401 : Int) * ((1 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G030082F00AtanP3 * (q11EdgeS002G030082F00AtanDown ^ 2)) = q11EdgeS002G030082F00AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G030082F00AtanDown ^ 2) 3 q11EdgeS002G030082F00AtanP3 q11EdgeS002G030082F00AtanP4 q11EdgeS002G030082F00AtanP3_exact hBridge19
private theorem root158SharedFracBridge_d8d906257e71e76f : q11EdgeS002G030082F00AtanP5 = N3.frac (4305923908310787788460241158825425768553426278095811758732448239197457900524999889731020350631328001) (((1 * 2 ^ 370 : Nat) : Int)) := by simp only [q11EdgeS002G030082F00AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G030082F00AtanP5_exact : (q11EdgeS002G030082F00AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G030082F00AtanP5 := by
  have hBridge1 : q11EdgeS002G030082F00AtanP5 = N3.frac (4305923908310787788460241158825425768553426278095811758732448239197457900524999889731020350631328001) (((1 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_d8d906257e71e76f
  have hBridge2 : q11EdgeS002G030082F00AtanP4 = N3.frac (50962776503340173790498961871907978892658992720886151021002105043264829082342401) (((1 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_8693b6aca7e45924
  have hBridge3 : q11EdgeS002G030082F00AtanDown = N3.frac (9191928449) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (9191928449 : Int) * (9191928449 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (84491548611535545601 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS002G030082F00AtanDown * q11EdgeS002G030082F00AtanDown) = N3.frac (84491548611535545601) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G030082F00AtanDown ^ 2) = (q11EdgeS002G030082F00AtanDown * q11EdgeS002G030082F00AtanDown) := pow_two q11EdgeS002G030082F00AtanDown
  have hBridge10 : (q11EdgeS002G030082F00AtanDown ^ 2) = N3.frac (84491548611535545601) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (50962776503340173790498961871907978892658992720886151021002105043264829082342401 : Int) * (84491548611535545601 : Int) * (((1 * 2 ^ 370 : Nat) : Int) : Int) = (4305923908310787788460241158825425768553426278095811758732448239197457900524999889731020350631328001 : Int) * ((1 * 2 ^ 296 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G030082F00AtanP4 * (q11EdgeS002G030082F00AtanDown ^ 2)) = N3.frac (4305923908310787788460241158825425768553426278095811758732448239197457900524999889731020350631328001) (((1 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4305923908310787788460241158825425768553426278095811758732448239197457900524999889731020350631328001 : Int) * ((1 * 2 ^ 370 : Nat) : Int) = (4305923908310787788460241158825425768553426278095811758732448239197457900524999889731020350631328001 : Int) * ((1 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G030082F00AtanP4 * (q11EdgeS002G030082F00AtanDown ^ 2)) = q11EdgeS002G030082F00AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G030082F00AtanDown ^ 2) 4 q11EdgeS002G030082F00AtanP4 q11EdgeS002G030082F00AtanP5 q11EdgeS002G030082F00AtanP4_exact hBridge19
private theorem root158SharedFracBridge_10c2447660311d8a : q11EdgeS002G030082F00AtanP6 = N3.frac (363814179216614051931730220452635833702511950623637915305160068789106605820296424952987004951468047357999041894723673601) (((1 * 2 ^ 444 : Nat) : Int)) := by simp only [q11EdgeS002G030082F00AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G030082F00AtanP6_exact : (q11EdgeS002G030082F00AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G030082F00AtanP6 := by
  have hBridge1 : q11EdgeS002G030082F00AtanP6 = N3.frac (363814179216614051931730220452635833702511950623637915305160068789106605820296424952987004951468047357999041894723673601) (((1 * 2 ^ 444 : Nat) : Int)) := root158SharedFracBridge_10c2447660311d8a
  have hBridge2 : q11EdgeS002G030082F00AtanP5 = N3.frac (4305923908310787788460241158825425768553426278095811758732448239197457900524999889731020350631328001) (((1 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_d8d906257e71e76f
  have hBridge3 : q11EdgeS002G030082F00AtanDown = N3.frac (9191928449) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (9191928449 : Int) * (9191928449 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (84491548611535545601 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS002G030082F00AtanDown * q11EdgeS002G030082F00AtanDown) = N3.frac (84491548611535545601) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G030082F00AtanDown ^ 2) = (q11EdgeS002G030082F00AtanDown * q11EdgeS002G030082F00AtanDown) := pow_two q11EdgeS002G030082F00AtanDown
  have hBridge10 : (q11EdgeS002G030082F00AtanDown ^ 2) = N3.frac (84491548611535545601) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4305923908310787788460241158825425768553426278095811758732448239197457900524999889731020350631328001 : Int) * (84491548611535545601 : Int) * (((1 * 2 ^ 444 : Nat) : Int) : Int) = (363814179216614051931730220452635833702511950623637915305160068789106605820296424952987004951468047357999041894723673601 : Int) * ((1 * 2 ^ 370 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G030082F00AtanP5 * (q11EdgeS002G030082F00AtanDown ^ 2)) = N3.frac (363814179216614051931730220452635833702511950623637915305160068789106605820296424952987004951468047357999041894723673601) (((1 * 2 ^ 444 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (363814179216614051931730220452635833702511950623637915305160068789106605820296424952987004951468047357999041894723673601 : Int) * ((1 * 2 ^ 444 : Nat) : Int) = (363814179216614051931730220452635833702511950623637915305160068789106605820296424952987004951468047357999041894723673601 : Int) * ((1 * 2 ^ 444 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G030082F00AtanP5 * (q11EdgeS002G030082F00AtanDown ^ 2)) = q11EdgeS002G030082F00AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G030082F00AtanDown ^ 2) 5 q11EdgeS002G030082F00AtanP5 q11EdgeS002G030082F00AtanP6 q11EdgeS002G030082F00AtanP5_exact hBridge19
def q11EdgeS002G030082F00AtanSeries : QI := ⟨((1707388462884126896340853340648359002787457016453586049902909894587366947364799498945573890898218844900913980348023354172642145751237080256908046661 : Rat) / (4095 * 2 ^ 481)), ((1707388462907382163907738778908024512841308114641213349201912773781435392785011122293938778572745759819655867811007370823371585808236052867918646971 : Rat) / (4095 * 2 ^ 481))⟩
def q11EdgeS002G030082F00AtanShifted : QI := ⟨((1707388462884126896340853340648359002787457016453586049902909894587366947364799498945573890898218844900913980348023354172642145751237080256908046661 : Rat) / (4095 * 2 ^ 481)), ((1707388462907382163907738778908024512841308114641213349201912773781435392785011122293938778572745759819655867811007370823371585808236052867918646971 : Rat) / (4095 * 2 ^ 481))⟩
def q11EdgeS002G030082F00AtanPositive : QI := ⟨((733439458939446353047540536501489030196007154956103240594158462306231371259722501159718274586190582329433670543045112397937157990417564438343996193896605087617649 : Rat) / (78105926513671875 * 2 ^ 481)), ((733439458939889912077972685270774335065257023439601956176422560914938780432694114106133677196572592161103829356205703768895950731934070134041383792202628786105743 : Rat) / (78105926513671875 * 2 ^ 481))⟩
def q11EdgeS002G030082F00AtanValue : QI := ⟨((1653682745257 : Rat) / 1099511627776), ((1653682745259 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_a92144d17d80e27c : q11EdgeS002G030082F00AtanSeries.lo = N3.frac (1707388462884126896340853340648359002787457016453586049902909894587366947364799498945573890898218844900913980348023354172642145751237080256908046661) (((4095 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS002G030082F00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_9877e5dd993b72d6 : q11EdgeS002G030082F00AtanSeries.hi = N3.frac (1707388462907382163907738778908024512841308114641213349201912773781435392785011122293938778572745759819655867811007370823371585808236052867918646971) (((4095 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS002G030082F00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G030082F00AtanSeries_exact : atser q11EdgeS002G030082F00AtanRatio = q11EdgeS002G030082F00AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G030082F00AtanRatio q11EdgeS002G030082F00AtanDown q11EdgeS002G030082F00AtanUp q11EdgeS002G030082F00AtanH0 q11EdgeS002G030082F00AtanP6 q11EdgeS002G030082F00AtanSeries
    q11EdgeS002G030082F00AtanDown_exact q11EdgeS002G030082F00AtanUp_exact q11EdgeS002G030082F00AtanH0_exact q11EdgeS002G030082F00AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G030082F00AtanDown = N3.frac (9191928449) (137438953472) := rfl
  have hBridge5 : q11EdgeS002G030082F00AtanUp = N3.frac (73535427593) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G030082F00AtanH0 = N3.frac (756419430001105043118569247751076865461524009797824113539773511530694787052978623437125355962661459930950728607087) (((315 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_af9e32b24fc84c02
  have hBridge7 : q11EdgeS002G030082F00AtanP6 = N3.frac (363814179216614051931730220452635833702511950623637915305160068789106605820296424952987004951468047357999041894723673601) (((1 * 2 ^ 444 : Nat) : Int)) := root158SharedFracBridge_10c2447660311d8a
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (137438953472 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 137438953471 rfl
  have hInt10 : (0 : Int) * 137438953472 ≤ (9191928449 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9191928449 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS002G030082F00AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((315 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt14 : (((315 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt15 : (9191928449 : Int) * (756419430001105043118569247751076865461524009797824113539773511530694787052978623437125355962661459930950728607087 : Int) * (((315 * 2 ^ 407 : Nat) : Int) : Int) = (6952953278003521547278948348579652710021528060557174207544450233655622949848271078960570722252439655295179577900761138318063 : Int) * 137438953472 * ((315 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G030082F00AtanDown * q11EdgeS002G030082F00AtanH0) = N3.frac (6952953278003521547278948348579652710021528060557174207544450233655622949848271078960570722252439655295179577900761138318063) (((315 * 2 ^ 407 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (9191928449 : Int) * (363814179216614051931730220452635833702511950623637915305160068789106605820296424952987004951468047357999041894723673601 : Int) * (((1 * 2 ^ 481 : Nat) : Int) : Int) = (3344153904090779237404434419171624976846952601699900645568553352801385991333411690138354738340703008824470680906853398366822174849 : Int) * 137438953472 * ((1 * 2 ^ 444 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS002G030082F00AtanDown * q11EdgeS002G030082F00AtanP6) = N3.frac (3344153904090779237404434419171624976846952601699900645568553352801385991333411690138354738340703008824470680906853398366822174849) (((1 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (3344153904090779237404434419171624976846952601699900645568553352801385991333411690138354738340703008824470680906853398366822174849 : Int) * 1 * (((13 * 2 ^ 481 : Nat) : Int) : Int) = (3344153904090779237404434419171624976846952601699900645568553352801385991333411690138354738340703008824470680906853398366822174849 : Int) * ((1 * 2 ^ 481 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS002G030082F00AtanDown * q11EdgeS002G030082F00AtanP6) / (13 : Rat)) = N3.frac (3344153904090779237404434419171624976846952601699900645568553352801385991333411690138354738340703008824470680906853398366822174849) (((13 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((315 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt30 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((4095 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt32 : ((6952953278003521547278948348579652710021528060557174207544450233655622949848271078960570722252439655295179577900761138318063 : Int) * ((13 * 2 ^ 481 : Nat) : Int) - (3344153904090779237404434419171624976846952601699900645568553352801385991333411690138354738340703008824470680906853398366822174849 : Int) * ((315 * 2 ^ 407 : Nat) : Int)) * (((4095 * 2 ^ 481 : Nat) : Int) : Int) = (1707388462884126896340853340648359002787457016453586049902909894587366947364799498945573890898218844900913980348023354172642145751237080256908046661 : Int) * ((315 * 2 ^ 407 : Nat) : Int) * ((13 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS002G030082F00AtanDown * q11EdgeS002G030082F00AtanH0) - ((q11EdgeS002G030082F00AtanDown * q11EdgeS002G030082F00AtanP6) / (13 : Rat))) = N3.frac (1707388462884126896340853340648359002787457016453586049902909894587366947364799498945573890898218844900913980348023354172642145751237080256908046661) (((4095 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((315 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt35 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((4095 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt37 : ((6952953278003521547278948348579652710021528060557174207544450233655622949848271078960570722252439655295179577900761138318063 : Int) * ((13 * 2 ^ 481 : Nat) : Int) + (3344153904090779237404434419171624976846952601699900645568553352801385991333411690138354738340703008824470680906853398366822174849 : Int) * ((315 * 2 ^ 407 : Nat) : Int)) * (((4095 * 2 ^ 481 : Nat) : Int) : Int) = (1707388462884129003157812917839278567581141094577321463483048965524773655553411763818748430947583632064399134990918913589171117068878051354878201531 : Int) * ((315 * 2 ^ 407 : Nat) : Int) * ((13 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS002G030082F00AtanDown * q11EdgeS002G030082F00AtanH0) + ((q11EdgeS002G030082F00AtanDown * q11EdgeS002G030082F00AtanP6) / (13 : Rat))) = N3.frac (1707388462884129003157812917839278567581141094577321463483048965524773655553411763818748430947583632064399134990918913589171117068878051354878201531) (((4095 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((73535427593 : Int) * 137438953472 - (9191928449 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 137438953472 := rfl
  have hBridge43 : (q11EdgeS002G030082F00AtanUp - q11EdgeS002G030082F00AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((4095 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((4095 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt47 : ((1707388462884129003157812917839278567581141094577321463483048965524773655553411763818748430947583632064399134990918913589171117068878051354878201531 : Int) * 1099511627776 + (1 : Int) * ((4095 * 2 ^ 481 : Nat) : Int)) * (((4095 * 2 ^ 481 : Nat) : Int) : Int) = (1707388462907382163907738778908024512841308114641213349201912773781435392785011122293938778572745759819655867811007370823371585808236052867918646971 : Int) * ((4095 * 2 ^ 481 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS002G030082F00AtanDown * q11EdgeS002G030082F00AtanH0) + ((q11EdgeS002G030082F00AtanDown * q11EdgeS002G030082F00AtanP6) / (13 : Rat))) + (q11EdgeS002G030082F00AtanUp - q11EdgeS002G030082F00AtanDown)) = N3.frac (1707388462907382163907738778908024512841308114641213349201912773781435392785011122293938778572745759819655867811007370823371585808236052867918646971) (((4095 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS002G030082F00AtanSeries.lo = N3.frac (1707388462884126896340853340648359002787457016453586049902909894587366947364799498945573890898218844900913980348023354172642145751237080256908046661) (((4095 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_a92144d17d80e27c
  have hBridge52 : q11EdgeS002G030082F00AtanSeries.hi = N3.frac (1707388462907382163907738778908024512841308114641213349201912773781435392785011122293938778572745759819655867811007370823371585808236052867918646971) (((4095 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_9877e5dd993b72d6
  have hInt53 : (((4095 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt54 : (((4095 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt55 : (1707388462884126896340853340648359002787457016453586049902909894587366947364799498945573890898218844900913980348023354172642145751237080256908046661 : Int) * ((4095 * 2 ^ 481 : Nat) : Int) = (1707388462884126896340853340648359002787457016453586049902909894587366947364799498945573890898218844900913980348023354172642145751237080256908046661 : Int) * ((4095 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS002G030082F00AtanDown * q11EdgeS002G030082F00AtanH0) - ((q11EdgeS002G030082F00AtanDown * q11EdgeS002G030082F00AtanP6) / (13 : Rat))) = q11EdgeS002G030082F00AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((4095 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt58 : (((4095 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt59 : (1707388462907382163907738778908024512841308114641213349201912773781435392785011122293938778572745759819655867811007370823371585808236052867918646971 : Int) * ((4095 * 2 ^ 481 : Nat) : Int) = (1707388462907382163907738778908024512841308114641213349201912773781435392785011122293938778572745759819655867811007370823371585808236052867918646971 : Int) * ((4095 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS002G030082F00AtanDown * q11EdgeS002G030082F00AtanH0) + ((q11EdgeS002G030082F00AtanDown * q11EdgeS002G030082F00AtanP6) / (13 : Rat))) + (q11EdgeS002G030082F00AtanUp - q11EdgeS002G030082F00AtanDown)) = q11EdgeS002G030082F00AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_bdb0d0d821c72e51 : q11EdgeS002G030082F00AtanShifted.lo = N3.frac (1707388462884126896340853340648359002787457016453586049902909894587366947364799498945573890898218844900913980348023354172642145751237080256908046661) (((4095 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS002G030082F00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_e34b763a94dfdba6 : q11EdgeS002G030082F00AtanShifted.hi = N3.frac (1707388462907382163907738778908024512841308114641213349201912773781435392785011122293938778572745759819655867811007370823371585808236052867918646971) (((4095 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS002G030082F00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G030082F00AtanShifted_exact : atanS q11EdgeS002G030082F00AtanReduced = q11EdgeS002G030082F00AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G030082F00AtanReduced q11EdgeS002G030082F00AtanRatio q11EdgeS002G030082F00AtanIndex q11EdgeS002G030082F00AtanSeries q11EdgeS002G030082F00AtanShifted
    q11EdgeS002G030082F00AtanIndex_exact q11EdgeS002G030082F00AtanRatio_exact q11EdgeS002G030082F00AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G030082F00AtanSeries.lo = N3.frac (1707388462884126896340853340648359002787457016453586049902909894587366947364799498945573890898218844900913980348023354172642145751237080256908046661) (((4095 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_a92144d17d80e27c
  have hBridge5 : q11EdgeS002G030082F00AtanSeries.hi = N3.frac (1707388462907382163907738778908024512841308114641213349201912773781435392785011122293938778572745759819655867811007370823371585808236052867918646971) (((4095 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_9877e5dd993b72d6
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((4095 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt8 : (((4095 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt9 : ((0 : Int) * ((4095 * 2 ^ 481 : Nat) : Int) + (1707388462884126896340853340648359002787457016453586049902909894587366947364799498945573890898218844900913980348023354172642145751237080256908046661 : Int) * 1) * (((4095 * 2 ^ 481 : Nat) : Int) : Int) = (1707388462884126896340853340648359002787457016453586049902909894587366947364799498945573890898218844900913980348023354172642145751237080256908046661 : Int) * 1 * ((4095 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS002G030082F00AtanSeries.lo) = N3.frac (1707388462884126896340853340648359002787457016453586049902909894587366947364799498945573890898218844900913980348023354172642145751237080256908046661) (((4095 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((4095 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt13 : (((4095 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt14 : ((0 : Int) * ((4095 * 2 ^ 481 : Nat) : Int) + (1707388462907382163907738778908024512841308114641213349201912773781435392785011122293938778572745759819655867811007370823371585808236052867918646971 : Int) * 1) * (((4095 * 2 ^ 481 : Nat) : Int) : Int) = (1707388462907382163907738778908024512841308114641213349201912773781435392785011122293938778572745759819655867811007370823371585808236052867918646971 : Int) * 1 * ((4095 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS002G030082F00AtanSeries.hi) = N3.frac (1707388462907382163907738778908024512841308114641213349201912773781435392785011122293938778572745759819655867811007370823371585808236052867918646971) (((4095 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS002G030082F00AtanShifted.lo = N3.frac (1707388462884126896340853340648359002787457016453586049902909894587366947364799498945573890898218844900913980348023354172642145751237080256908046661) (((4095 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_bdb0d0d821c72e51
  have hBridge17 : q11EdgeS002G030082F00AtanShifted.hi = N3.frac (1707388462907382163907738778908024512841308114641213349201912773781435392785011122293938778572745759819655867811007370823371585808236052867918646971) (((4095 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_e34b763a94dfdba6
  have hInt18 : (((4095 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt19 : (((4095 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt20 : (1707388462884126896340853340648359002787457016453586049902909894587366947364799498945573890898218844900913980348023354172642145751237080256908046661 : Int) * ((4095 * 2 ^ 481 : Nat) : Int) = (1707388462884126896340853340648359002787457016453586049902909894587366947364799498945573890898218844900913980348023354172642145751237080256908046661 : Int) * ((4095 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS002G030082F00AtanSeries.lo) = q11EdgeS002G030082F00AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((4095 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt23 : (((4095 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt24 : (1707388462907382163907738778908024512841308114641213349201912773781435392785011122293938778572745759819655867811007370823371585808236052867918646971 : Int) * ((4095 * 2 ^ 481 : Nat) : Int) = (1707388462907382163907738778908024512841308114641213349201912773781435392785011122293938778572745759819655867811007370823371585808236052867918646971 : Int) * ((4095 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS002G030082F00AtanSeries.hi) = q11EdgeS002G030082F00AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS002G030082F00AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_14de742368a88076 : q11EdgeS002G030082F00AtanPositive.lo = N3.frac (733439458939446353047540536501489030196007154956103240594158462306231371259722501159718274586190582329433670543045112397937157990417564438343996193896605087617649) (((78105926513671875 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS002G030082F00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_115cdfb26d13247d : q11EdgeS002G030082F00AtanPositive.hi = N3.frac (733439458939889912077972685270774335065257023439601956176422560914938780432694114106133677196572592161103829356205703768895950731934070134041383792202628786105743) (((78105926513671875 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS002G030082F00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G030082F00AtanPositive_exact : atanP q11EdgeS002G030082F00AtanMagnitude = q11EdgeS002G030082F00AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G030082F00AtanMagnitude q11EdgeS002G030082F00AtanReduced q11EdgeS002G030082F00AtanShifted q11EdgeS002G030082F00AtanPositive
    q11EdgeS002G030082F00AtanReduced_exact q11EdgeS002G030082F00AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G030082F00AtanMagnitude = N3.frac (129862709200115287083) (8685228612500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (8685228612500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8685228612499999999 rfl
  have hInt7 : (1 : Int) * 8685228612500000000 < (129862709200115287083 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 121177480587615287082 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G030082F00AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G030082F00AtanShifted.lo = N3.frac (1707388462884126896340853340648359002787457016453586049902909894587366947364799498945573890898218844900913980348023354172642145751237080256908046661) (((4095 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_bdb0d0d821c72e51
  have hBridge24 : q11EdgeS002G030082F00AtanShifted.hi = N3.frac (1707388462907382163907738778908024512841308114641213349201912773781435392785011122293938778572745759819655867811007370823371585808236052867918646971) (((4095 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_e34b763a94dfdba6
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((4095 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt32 : (((78105926513671875 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt33 : ((157079632679489661923 : Int) * ((4095 * 2 ^ 481 : Nat) : Int) - (1707388462907382163907738778908024512841308114641213349201912773781435392785011122293938778572745759819655867811007370823371585808236052867918646971 : Int) * 100000000000000000000) * (((78105926513671875 * 2 ^ 481 : Nat) : Int) : Int) = (733439458939446353047540536501489030196007154956103240594158462306231371259722501159718274586190582329433670543045112397937157990417564438343996193896605087617649 : Int) * 100000000000000000000 * ((4095 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G030082F00AtanShifted.hi) = N3.frac (733439458939446353047540536501489030196007154956103240594158462306231371259722501159718274586190582329433670543045112397937157990417564438343996193896605087617649) (((78105926513671875 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((4095 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt42 : (((78105926513671875 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt43 : ((314159265358979323847 : Int) * ((4095 * 2 ^ 481 : Nat) : Int) - (1707388462884126896340853340648359002787457016453586049902909894587366947364799498945573890898218844900913980348023354172642145751237080256908046661 : Int) * 200000000000000000000) * (((78105926513671875 * 2 ^ 481 : Nat) : Int) : Int) = (733439458939889912077972685270774335065257023439601956176422560914938780432694114106133677196572592161103829356205703768895950731934070134041383792202628786105743 : Int) * 200000000000000000000 * ((4095 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G030082F00AtanShifted.lo) = N3.frac (733439458939889912077972685270774335065257023439601956176422560914938780432694114106133677196572592161103829356205703768895950731934070134041383792202628786105743) (((78105926513671875 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G030082F00AtanPositive.lo = N3.frac (733439458939446353047540536501489030196007154956103240594158462306231371259722501159718274586190582329433670543045112397937157990417564438343996193896605087617649) (((78105926513671875 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_14de742368a88076
  have hBridge46 : q11EdgeS002G030082F00AtanPositive.hi = N3.frac (733439458939889912077972685270774335065257023439601956176422560914938780432694114106133677196572592161103829356205703768895950731934070134041383792202628786105743) (((78105926513671875 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_115cdfb26d13247d
  have hInt47 : (((78105926513671875 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt48 : (((78105926513671875 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt49 : (733439458939446353047540536501489030196007154956103240594158462306231371259722501159718274586190582329433670543045112397937157990417564438343996193896605087617649 : Int) * ((78105926513671875 * 2 ^ 481 : Nat) : Int) = (733439458939446353047540536501489030196007154956103240594158462306231371259722501159718274586190582329433670543045112397937157990417564438343996193896605087617649 : Int) * ((78105926513671875 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G030082F00AtanShifted.hi) = q11EdgeS002G030082F00AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((78105926513671875 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt52 : (((78105926513671875 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt53 : (733439458939889912077972685270774335065257023439601956176422560914938780432694114106133677196572592161103829356205703768895950731934070134041383792202628786105743 : Int) * ((78105926513671875 * 2 ^ 481 : Nat) : Int) = (733439458939889912077972685270774335065257023439601956176422560914938780432694114106133677196572592161103829356205703768895950731934070134041383792202628786105743 : Int) * ((78105926513671875 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G030082F00AtanShifted.lo) = q11EdgeS002G030082F00AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G030082F00AtanValue_exact : atanI q11EdgeS002G030082F00AtanArgument = q11EdgeS002G030082F00AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G030082F00AtanArgument q11EdgeS002G030082F00AtanMagnitude q11EdgeS002G030082F00AtanPositive q11EdgeS002G030082F00AtanValue
    q11EdgeS002G030082F00AtanMagnitude_exact q11EdgeS002G030082F00AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G030082F00AtanArgument = N3.frac (129862709200115287083) (8685228612500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (8685228612500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8685228612499999999 rfl
  have hInt7 : (0 : Int) * 8685228612500000000 ≤ (129862709200115287083 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 129862709200115287083 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G030082F00AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G030082F00AtanPositive.lo = N3.frac (733439458939446353047540536501489030196007154956103240594158462306231371259722501159718274586190582329433670543045112397937157990417564438343996193896605087617649) (((78105926513671875 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_14de742368a88076
  have hBridge10 : q11EdgeS002G030082F00AtanPositive.hi = N3.frac (733439458939889912077972685270774335065257023439601956176422560914938780432694114106133677196572592161103829356205703768895950731934070134041383792202628786105743) (((78105926513671875 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_115cdfb26d13247d
  have hInt11 : 0 < ((78105926513671875 * 2 ^ 481) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 78105926513671875 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt12 : (1653682745257 : Int) * ((78105926513671875 * 2 ^ 481 : Nat) : Int) ≤ (733439458939446353047540536501489030196007154956103240594158462306231371259722501159718274586190582329433670543045112397937157990417564438343996193896605087617649 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 99114827655802152735436685981763461087603860385988450272128228160500817385323518579910588801180542681346044303092702964527185667763566187723176126724353896218624 rfl
  have hInt13 : (733439458939446353047540536501489030196007154956103240594158462306231371259722501159718274586190582329433670543045112397937157990417564438343996193896605087617649 : Int) * 1099511627776 < ((1653682745257 : Int)+1) * ((78105926513671875 * 2 ^ 481 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 388539298074483041184990279960734403522706098804878281858618527426729760864300360448129476660741134789795438353087111212293930222994396166145623873275646103781375 rfl
  have hBridge14 : (rdn q11EdgeS002G030082F00AtanPositive.lo) = N3.frac (1653682745257) 1099511627776 := root129_rdn_cert (1653682745257 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((78105926513671875 * 2 ^ 481) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 78105926513671875 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt16 : ((1653682745259 : Int)-1) * ((78105926513671875 * 2 ^ 481 : Nat) : Int) < (733439458939889912077972685270774335065257023439601956176422560914938780432694114106133677196572592161103829356205703768895950731934070134041383792202628786105743 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 99159013490713172853290348984607340842887266655576414926641819658962332889134427971393670545350938592838631224594549832332862024815561558105713037400417991917567 rfl
  have hInt17 : (733439458939889912077972685270774335065257023439601956176422560914938780432694114106133677196572592161103829356205703768895950731934070134041383792202628786105743 : Int) * 1099511627776 ≤ (1653682745259 : Int) * ((78105926513671875 * 2 ^ 481 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 388495112239572021067136616957890523767422692535290317204104935928268245360489451056646394916570738878302851431585264344488253865942400795763086962599582008082432 rfl
  have hBridge18 : (rup q11EdgeS002G030082F00AtanPositive.hi) = N3.frac (1653682745259) 1099511627776 := root129_rup_cert (1653682745259 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G030082F00AtanValue.lo = N3.frac (1653682745257) (1099511627776) := rfl
  have hBridge20 : q11EdgeS002G030082F00AtanValue.hi = N3.frac (1653682745259) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1653682745257 : Int) * 1099511627776 = (1653682745257 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G030082F00AtanPositive.lo) = q11EdgeS002G030082F00AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1653682745259 : Int) * 1099511627776 = (1653682745259 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G030082F00AtanPositive.hi) = q11EdgeS002G030082F00AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G030082F00 : EV := ⟨⟨((518911365519 : Rat) / 1099511627776), ((518911365523 : Rat) / 1099511627776)⟩, ⟨((2337173336707 : Rat) / 2199023255552), ((2337173336709 : Rat) / 2199023255552)⟩, ⟨((1653682745257 : Rat) / 1099511627776), ((1653682745259 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS002G030082F00AtU_exact : edge q11EdgeS002G030082F00U q11EdgeS002G030082Y = q11EdgeS002G030082F00 := by
  refine q11Edge082_exact q11EdgeS002G030082F00U q11EdgeS002G030082Y q11EdgeS002G030082F00LogArgument q11EdgeS002G030082F00AtanArgument q11EdgeS002G030082F00LogValue q11EdgeS002G030082F00AtanValue q11EdgeS002G030082F00
    q11EdgeS002G030082F00LogArgument_exact q11EdgeS002G030082F00AtanArgument_exact q11EdgeS002G030082F00LogValue_exact q11EdgeS002G030082F00AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G030082F00U = N3.frac (909038964400807009581) (314755472843930845000) := rfl
  have hBridge5 : q11EdgeS002G030082Y = N3.frac (12159320057500000) (62951094568786169) := rfl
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
  have hInt17 : 0 < (314755472843930845000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 314755472843930844999 rfl
  have hInt18 : (0 : Int) * 314755472843930845000 ≤ (909038964400807009581 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 909038964400807009581 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G030082F00U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (62951094568786169 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 62951094568786168 rfl
  have hInt22 : (0 : Int) * 62951094568786169 ≤ (12159320057500000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12159320057500000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G030082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G030082F00LogValue.lo = N3.frac (2337173336707) (1099511627776) := rfl
  have hBridge25 : q11EdgeS002G030082F00LogValue.hi = N3.frac (2337173336709) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (2337173336707 : Int) * (2199023255552 : Int) = (2337173336707 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G030082F00LogValue.lo) = N3.frac (2337173336707) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (2337173336709 : Int) * (2199023255552 : Int) = (2337173336709 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G030082F00LogValue.hi) = N3.frac (2337173336709) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G030082F00AtanValue.lo = N3.frac (1653682745257) (1099511627776) := rfl
  have hBridge37 : q11EdgeS002G030082F00AtanValue.hi = N3.frac (1653682745259) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((2337173336707 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (138150081155 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G030082F00LogValue.lo) - (1 : Rat)) = N3.frac (138150081155) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (314755472843930845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (138430920919213986955330060288000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (909038964400807009581 : Int) * (138150081155 : Int) * (138430920919213986955330060288000 : Int) = (25116761341005728864221602509211 : Int) * 314755472843930845000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS002G030082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G030082F00LogValue.lo) - (1 : Rat))) = N3.frac (25116761341005728864221602509211) (138430920919213986955330060288000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (62951094568786169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (2162983139362718546177032192 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (12159320057500000 : Int) * (1653682745257 : Int) * (2162983139362718546177032192 : Int) = (628364305410784471633671875 : Int) * 62951094568786169 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS002G030082Y * q11EdgeS002G030082F00AtanValue.lo) = N3.frac (628364305410784471633671875) (2162983139362718546177032192) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (138430920919213986955330060288000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2162983139362718546177032192 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (138430920919213986955330060288000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((25116761341005728864221602509211 : Int) * 2162983139362718546177032192 + (628364305410784471633671875 : Int) * 138430920919213986955330060288000) * (138430920919213986955330060288000 : Int) = (65332076887295935048776602509211 : Int) * 138430920919213986955330060288000 * 2162983139362718546177032192 := rfl
  have hBridge57 : ((q11EdgeS002G030082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G030082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS002G030082Y * q11EdgeS002G030082F00AtanValue.lo)) = N3.frac (65332076887295935048776602509211) (138430920919213986955330060288000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((2337173336709 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (138150081157 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G030082F00LogValue.hi) - (1 : Rat)) = N3.frac (138150081157) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (314755472843930845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (692154604596069934776650301440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (909038964400807009581 : Int) * (138150081157 : Int) * (692154604596069934776650301440000 : Int) = (125583806706846722249909626565217 : Int) * 314755472843930845000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS002G030082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G030082F00LogValue.hi) - (1 : Rat))) = N3.frac (125583806706846722249909626565217) (692154604596069934776650301440000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (62951094568786169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (2162983139362718546177032192 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (12159320057500000 : Int) * (1653682745259 : Int) * (2162983139362718546177032192 : Int) = (628364305411544429137265625 : Int) * 62951094568786169 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS002G030082Y * q11EdgeS002G030082F00AtanValue.hi) = N3.frac (628364305411544429137265625) (2162983139362718546177032192) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (692154604596069934776650301440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (2162983139362718546177032192 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (692154604596069934776650301440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((125583806706846722249909626565217 : Int) * 2162983139362718546177032192 + (628364305411544429137265625 : Int) * 692154604596069934776650301440000) * (692154604596069934776650301440000 : Int) = (326660384438540939573834626565217 : Int) * 692154604596069934776650301440000 * 2162983139362718546177032192 := rfl
  have hBridge77 : ((q11EdgeS002G030082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G030082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS002G030082Y * q11EdgeS002G030082F00AtanValue.hi)) = N3.frac (326660384438540939573834626565217) (692154604596069934776650301440000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (138430920919213986955330060288000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (518911365519 : Int) * 138430920919213986955330060288000 ≤ (65332076887295935048776602509211 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 95508185353757342890838233972736 rfl
  have hInt80 : (65332076887295935048776602509211 : Int) * 1099511627776 < ((518911365519 : Int)+1) * 138430920919213986955330060288000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 42922735565456644064491826315263 rfl
  have hBridge81 : (rdn ((q11EdgeS002G030082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G030082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS002G030082Y * q11EdgeS002G030082F00AtanValue.lo))) = N3.frac (518911365519) 1099511627776 := root129_rdn_cert (518911365519 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (692154604596069934776650301440000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((518911365523 : Int)-1) * 692154604596069934776650301440000 < (326660384438540939573834626565217 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 667461211682281991651512540987391 rfl
  have hInt84 : (326660384438540939573834626565217 : Int) * 1099511627776 ≤ (518911365523 : Int) * 692154604596069934776650301440000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 24693392913787943125137760452608 rfl
  have hBridge85 : (rup ((q11EdgeS002G030082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G030082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS002G030082Y * q11EdgeS002G030082F00AtanValue.hi))) = N3.frac (518911365523) 1099511627776 := root129_rup_cert (518911365523 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G030082F00.g.lo = N3.frac (518911365519) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (518911365519 : Int) * 1099511627776 = (518911365519 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G030082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G030082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS002G030082Y * q11EdgeS002G030082F00AtanValue.lo))) = q11EdgeS002G030082F00.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G030082F00.g.hi = N3.frac (518911365523) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (518911365523 : Int) * 1099511627776 = (518911365523 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G030082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G030082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS002G030082Y * q11EdgeS002G030082F00AtanValue.hi))) = q11EdgeS002G030082F00.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G030082F00.l.lo = N3.frac (2337173336707) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (2337173336707 : Int) * 2199023255552 = (2337173336707 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G030082F00LogValue.lo) = q11EdgeS002G030082F00.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G030082F00.l.hi = N3.frac (2337173336709) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (2337173336709 : Int) * 2199023255552 = (2337173336709 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G030082F00LogValue.hi) = q11EdgeS002G030082F00.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G030082F00.a.lo = N3.frac (1653682745257) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1653682745257 : Int) * 1099511627776 = (1653682745257 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS002G030082F00AtanValue.lo = q11EdgeS002G030082F00.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G030082F00.a.hi = N3.frac (1653682745259) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1653682745259 : Int) * 1099511627776 = (1653682745259 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS002G030082F00AtanValue.hi = q11EdgeS002G030082F00.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G030082F00_exact : edge (q11EdgeS002G030082X + frequencyEdge 0) q11EdgeS002G030082Y = q11EdgeS002G030082F00 := by
  rw [q11EdgeS002G030082F00U_exact]
  exact q11EdgeS002G030082F00AtU_exact

end Li2Lean.P0.Q11Data
end
