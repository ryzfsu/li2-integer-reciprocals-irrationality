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
def q11EdgeS002G030082P01U : Rat := ((316813962831183760103 : Rat) / 157377736421965422500)
def q11EdgeS002G030082P01LogArgument : Rat := ((101295143696428196338108421730961454570609 : Rat) / 24767751921301621904721737785603506250000)
def q11EdgeS002G030082P01AtanArgument : Rat := ((45259137547311965729 : Rat) / 4342614306250000000)
theorem q11EdgeS002G030082P01U_exact : q11EdgeS002G030082X - pinnedEdge 1 = q11EdgeS002G030082P01U := by
  have hBridge1 : q11EdgeS002G030082X = N3.frac (751661227978841587081) (314755472843930845000) := rfl
  have hBridge2 : pinnedEdge 1 = N3.frac (12) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (314755472843930845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (157377736421965422500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((751661227978841587081 : Int) * 32 - (12 : Int) * 314755472843930845000) * (157377736421965422500 : Int) = (316813962831183760103 : Int) * 314755472843930845000 * 32 := rfl
  have hBridge7 : (q11EdgeS002G030082X - pinnedEdge 1) = N3.frac (316813962831183760103) (157377736421965422500) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS002G030082P01U = N3.frac (316813962831183760103) (157377736421965422500) := rfl
  have hInt9 : (157377736421965422500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (157377736421965422500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (316813962831183760103 : Int) * 157377736421965422500 = (316813962831183760103 : Int) * 157377736421965422500 := rfl
  have hBridge12 : (q11EdgeS002G030082X - pinnedEdge 1) = q11EdgeS002G030082P01U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS002G030082P01LogArgument_exact : q11EdgeS002G030082P01U ^ 2 + q11EdgeS002G030082Y ^ 2 = q11EdgeS002G030082P01LogArgument := by
  have hBridge1 : q11EdgeS002G030082P01U = N3.frac (316813962831183760103) (157377736421965422500) := rfl
  have hInt2 : (157377736421965422500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (157377736421965422500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (24767751921301621904721737785603506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (316813962831183760103 : Int) * (316813962831183760103 : Int) * (24767751921301621904721737785603506250000 : Int) = (100371087044798685067444359230961454570609 : Int) * 157377736421965422500 * 157377736421965422500 := rfl
  have hBridge6 : (q11EdgeS002G030082P01U * q11EdgeS002G030082P01U) = N3.frac (100371087044798685067444359230961454570609) (24767751921301621904721737785603506250000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G030082P01U ^ 2) = (q11EdgeS002G030082P01U * q11EdgeS002G030082P01U) := pow_two q11EdgeS002G030082P01U
  have hBridge8 : (q11EdgeS002G030082P01U ^ 2) = N3.frac (100371087044798685067444359230961454570609) (24767751921301621904721737785603506250000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G030082Y = N3.frac (12159320057500000) (62951094568786169) := rfl
  have hInt10 : (62951094568786169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (62951094568786169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3962840307408259504755478045696561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (12159320057500000 : Int) * (12159320057500000 : Int) * (3962840307408259504755478045696561 : Int) = (147849064260721803306250000000000 : Int) * 62951094568786169 * 62951094568786169 := rfl
  have hBridge14 : (q11EdgeS002G030082Y * q11EdgeS002G030082Y) = N3.frac (147849064260721803306250000000000) (3962840307408259504755478045696561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS002G030082Y ^ 2) = (q11EdgeS002G030082Y * q11EdgeS002G030082Y) := pow_two q11EdgeS002G030082Y
  have hBridge16 : (q11EdgeS002G030082Y ^ 2) = N3.frac (147849064260721803306250000000000) (3962840307408259504755478045696561) := hBridge15.trans hBridge14
  have hInt17 : (24767751921301621904721737785603506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3962840307408259504755478045696561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (24767751921301621904721737785603506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((100371087044798685067444359230961454570609 : Int) * 3962840307408259504755478045696561 + (147849064260721803306250000000000 : Int) * 24767751921301621904721737785603506250000) * (24767751921301621904721737785603506250000 : Int) = (101295143696428196338108421730961454570609 : Int) * 24767751921301621904721737785603506250000 * 3962840307408259504755478045696561 := rfl
  have hBridge21 : ((q11EdgeS002G030082P01U ^ 2) + (q11EdgeS002G030082Y ^ 2)) = N3.frac (101295143696428196338108421730961454570609) (24767751921301621904721737785603506250000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G030082P01LogArgument = N3.frac (101295143696428196338108421730961454570609) (24767751921301621904721737785603506250000) := rfl
  have hInt23 : (24767751921301621904721737785603506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (24767751921301621904721737785603506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (101295143696428196338108421730961454570609 : Int) * 24767751921301621904721737785603506250000 = (101295143696428196338108421730961454570609 : Int) * 24767751921301621904721737785603506250000 := rfl
  have hBridge26 : ((q11EdgeS002G030082P01U ^ 2) + (q11EdgeS002G030082Y ^ 2)) = q11EdgeS002G030082P01LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G030082P01AtanArgument_exact : q11EdgeS002G030082P01U / q11EdgeS002G030082Y = q11EdgeS002G030082P01AtanArgument := by
  have hBridge1 : q11EdgeS002G030082P01U = N3.frac (316813962831183760103) (157377736421965422500) := rfl
  have hBridge2 : q11EdgeS002G030082Y = N3.frac (12159320057500000) (62951094568786169) := rfl
  have hInt3 : (157377736421965422500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (62951094568786169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (4342614306250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (12159320057500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (316813962831183760103 : Int) * 62951094568786169 * (4342614306250000000 : Int) = (45259137547311965729 : Int) * 157377736421965422500 * (12159320057500000 : Int) := rfl
  have hBridge8 : (q11EdgeS002G030082P01U / q11EdgeS002G030082Y) = N3.frac (45259137547311965729) (4342614306250000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G030082P01AtanArgument = N3.frac (45259137547311965729) (4342614306250000000) := rfl
  have hInt10 : (4342614306250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (4342614306250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (45259137547311965729 : Int) * 4342614306250000000 = (45259137547311965729 : Int) * 4342614306250000000 := rfl
  have hBridge13 : (q11EdgeS002G030082P01U / q11EdgeS002G030082Y) = q11EdgeS002G030082P01AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G030082P01LogK : Int := 2
def q11EdgeS002G030082P01LogDown : Rat := ((562097786899 : Rat) / 549755813888)
def q11EdgeS002G030082P01LogUp : Rat := ((1124195573799 : Rat) / 1099511627776)
def q11EdgeS002G030082P01LogY : Rat := ((12341973011 : Rat) / 1111853600787)
theorem q11EdgeS002G030082P01LogK_exact : logRed q11EdgeS002G030082P01LogArgument = q11EdgeS002G030082P01LogK := by
  have hBridge1 : q11EdgeS002G030082P01LogArgument = N3.frac (101295143696428196338108421730961454570609) (24767751921301621904721737785603506250000) := rfl
  have hInt2 : (24767751921301621904721737785603506250000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-540972194596335242523925809596600333711 : Int) * 101295143696428196338108421730961454570609 + (2212467904294484661951959800378482117218 : Int) * 24767751921301621904721737785603506250000 = 1 := rfl
  have hBridge4 : q11EdgeS002G030082P01LogArgument.num = (101295143696428196338108421730961454570609 : Int) ∧ q11EdgeS002G030082P01LogArgument.den = (24767751921301621904721737785603506250000 : Nat) := N3.canonical hInt2 (-540972194596335242523925809596600333711) (2212467904294484661951959800378482117218) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 136 ≤ 101295143696428196338108421730961454570609 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (101295143696428196338108421730961454570609 : Nat) < 2 ^ (136 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 101295143696428196338108421730961454570609 = 136 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 134 ≤ 24767751921301621904721737785603506250000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (24767751921301621904721737785603506250000 : Nat) < 2 ^ (134 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 24767751921301621904721737785603506250000 = 134 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (24767751921301621904721737785603506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (99071007685206487618886951142414025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (101295143696428196338108421730961454570609 : Int) * 1 * (99071007685206487618886951142414025000000 : Int) = (101295143696428196338108421730961454570609 : Int) * 24767751921301621904721737785603506250000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS002G030082P01LogArgument / pow2z (2 : Int)) = N3.frac (101295143696428196338108421730961454570609) (99071007685206487618886951142414025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (99071007685206487618886951142414025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 99071007685206487618886951142414024999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (101295143696428196338108421730961454570609 : Int) * 3 ≤ (4 : Int) * 99071007685206487618886951142414025000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 92398599651541361461222539376771736288173 rfl
  have hBridge42 : (q11EdgeS002G030082P01LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (99071007685206487618886951142414025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 99071007685206487618886951142414024999999 rfl
  have hInt45 : (2 : Int) * 99071007685206487618886951142414025000000 ≤ (101295143696428196338108421730961454570609 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 105743415718871613776551362908056313711827 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS002G030082P01LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (136 : Int) - 134 = 2 := rfl
  have he : (Nat.log2 q11EdgeS002G030082P01LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G030082P01LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 101295143696428196338108421730961454570609 : Int) - (Nat.log2 24767751921301621904721737785603506250000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS002G030082P01LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS002G030082P01LogDown_exact : rdn (q11EdgeS002G030082P01LogArgument / pow2z q11EdgeS002G030082P01LogK) = q11EdgeS002G030082P01LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G030082P01LogK = pow2z (2 : Int) := by simp only [q11EdgeS002G030082P01LogK]
  have hBridge8 : pow2z q11EdgeS002G030082P01LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G030082P01LogArgument = N3.frac (101295143696428196338108421730961454570609) (24767751921301621904721737785603506250000) := rfl
  have hInt10 : (24767751921301621904721737785603506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (99071007685206487618886951142414025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (101295143696428196338108421730961454570609 : Int) * 1 * (99071007685206487618886951142414025000000 : Int) = (101295143696428196338108421730961454570609 : Int) * 24767751921301621904721737785603506250000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS002G030082P01LogArgument / pow2z q11EdgeS002G030082P01LogK) = N3.frac (101295143696428196338108421730961454570609) (99071007685206487618886951142414025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (99071007685206487618886951142414025000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1124195573798 : Int) * 99071007685206487618886951142414025000000 ≤ (101295143696428196338108421730961454570609 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 46816647990514456542794002685259767635584 rfl
  have hInt18 : (101295143696428196338108421730961454570609 : Int) * 1099511627776 < ((1124195573798 : Int)+1) * 99071007685206487618886951142414025000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 52254359694692031076092948457154257364415 rfl
  have hBridge19 : (rdn (q11EdgeS002G030082P01LogArgument / pow2z q11EdgeS002G030082P01LogK)) = N3.frac (1124195573798) 1099511627776 := root129_rdn_cert (1124195573798 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G030082P01LogDown = N3.frac (562097786899) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1124195573798 : Int) * 549755813888 = (562097786899 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS002G030082P01LogArgument / pow2z q11EdgeS002G030082P01LogK)) = q11EdgeS002G030082P01LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G030082P01LogUp_exact : rup (q11EdgeS002G030082P01LogArgument / pow2z q11EdgeS002G030082P01LogK) = q11EdgeS002G030082P01LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G030082P01LogK = pow2z (2 : Int) := by simp only [q11EdgeS002G030082P01LogK]
  have hBridge8 : pow2z q11EdgeS002G030082P01LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G030082P01LogArgument = N3.frac (101295143696428196338108421730961454570609) (24767751921301621904721737785603506250000) := rfl
  have hInt10 : (24767751921301621904721737785603506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (99071007685206487618886951142414025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (101295143696428196338108421730961454570609 : Int) * 1 * (99071007685206487618886951142414025000000 : Int) = (101295143696428196338108421730961454570609 : Int) * 24767751921301621904721737785603506250000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS002G030082P01LogArgument / pow2z q11EdgeS002G030082P01LogK) = N3.frac (101295143696428196338108421730961454570609) (99071007685206487618886951142414025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (99071007685206487618886951142414025000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1124195573799 : Int)-1) * 99071007685206487618886951142414025000000 < (101295143696428196338108421730961454570609 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 46816647990514456542794002685259767635583 rfl
  have hInt18 : (101295143696428196338108421730961454570609 : Int) * 1099511627776 ≤ (1124195573799 : Int) * 99071007685206487618886951142414025000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 52254359694692031076092948457154257364416 rfl
  have hBridge19 : (rup (q11EdgeS002G030082P01LogArgument / pow2z q11EdgeS002G030082P01LogK)) = N3.frac (1124195573799) 1099511627776 := root129_rup_cert (1124195573799 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G030082P01LogUp = N3.frac (1124195573799) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1124195573799 : Int) * 1099511627776 = (1124195573799 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS002G030082P01LogArgument / pow2z q11EdgeS002G030082P01LogK)) = q11EdgeS002G030082P01LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G030082P01LogY_exact : logCoordinate q11EdgeS002G030082P01LogDown = q11EdgeS002G030082P01LogY := by
  have hBridge1 : q11EdgeS002G030082P01LogDown = N3.frac (562097786899) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((562097786899 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (12341973011 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS002G030082P01LogDown - (1 : Rat)) = N3.frac (12341973011) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((562097786899 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (1111853600787 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS002G030082P01LogDown + (1 : Rat)) = N3.frac (1111853600787) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1111853600787 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1111853600787 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (12341973011 : Int) * 549755813888 * (1111853600787 : Int) = (12341973011 : Int) * 549755813888 * (1111853600787 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G030082P01LogDown - (1 : Rat)) / (q11EdgeS002G030082P01LogDown + (1 : Rat))) = N3.frac (12341973011) (1111853600787) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G030082P01LogDown = ((q11EdgeS002G030082P01LogDown - (1 : Rat)) / (q11EdgeS002G030082P01LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G030082P01LogDown = N3.frac (12341973011) (1111853600787) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G030082P01LogY = N3.frac (12341973011) (1111853600787) := rfl
  have hInt23 : (1111853600787 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1111853600787 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (12341973011 : Int) * 1111853600787 = (12341973011 : Int) * 1111853600787 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G030082P01LogDown = q11EdgeS002G030082P01LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G030082P01LogH0 : Rat := ((123512845613178918203509270725435774178682634005374038400375163629710674220038149384456131393344457933760508790685148680972 : Rat) / 123507772446695174796439967175135854770558388560196658736528994793096404336248908585627815208968786260918193957755202057985)
def q11EdgeS002G030082P01LogH1 : Rat := ((33305037718032273922954227373526017235048349511161132357287175081377362810793479709635191357419347 : Rat) / 99907726248956619714278769833042806430690178503420054270128742358430931592679355939434885567471065)
def q11EdgeS002G030082P01LogH2 : Rat := ((16164865020844660610306894962835807773504643708612389540034812279452806752 : Rat) / 80817211471807597287239330422183255212888656613057477061334984564475206385)
def q11EdgeS002G030082P01LogH3 : Rat := ((1868023031978073423493064949927488526970613019695 : Rat) / 13074908048259340727034040013288394956703692130933)
def q11EdgeS002G030082P01LogH4 : Rat := ((167898440050536191467508 : Rat) / 1510933636157021470801451)
def q11EdgeS002G030082P01LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G030082P01LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G030082P01LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G030082P01LogP1 : Rat := ((152324297804252406121 : Rat) / 1236218429583017567019369)
def q11EdgeS002G030082P01LogP2 : Rat := ((23202691701558574392701576625417918266641 : Rat) / 1528236005640702162900082598955786423510821158161)
def q11EdgeS002G030082P01LogP3 : Rat := ((3534333720608464278152712691407236073672161169509941898509561 : Rat) / 1889233514925372404117283048830257914067527037707837126109129509299420409)
def q11EdgeS002G030082P01LogP4 : Rat := ((538364902197575132253167979224581770782635532337404174913790341410842217973422881 : Rat) / 2335505288936648253061062151941260410068082094885144125795217353833450348919777151830945376901921)
def q11EdgeS002G030082P01LogP5 : Rat := ((82006055689700655088642479104580162769641326252365381916755160242483158854522324634253361474485854601 : Rat) / 2887194680572094995241453778120058942688377914394207606827950527630825036431792668235455420469400198307178560051420307849)
def q11EdgeS002G030082P01LogP6 : Rat := ((12491514848630070031751412327212999133420249462549061478228664379254037256714436683288671195696478498729153411233208412721 : Rat) / 3569203273917277314434559531250243706742973898781881766900275064207125329863918958692584475005937150293672976534689547344541353527150943325727281)
theorem q11EdgeS002G030082P01LogH6_exact : hsum (q11EdgeS002G030082P01LogY ^ 2) 6 0 = q11EdgeS002G030082P01LogH6 := by
  have hBridge1 : q11EdgeS002G030082P01LogY = N3.frac (12341973011) (1111853600787) := rfl
  have hInt2 : (1111853600787 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1111853600787 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1236218429583017567019369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (12341973011 : Int) * (12341973011 : Int) * (1236218429583017567019369 : Int) = (152324297804252406121 : Int) * 1111853600787 * 1111853600787 := rfl
  have hBridge6 : (q11EdgeS002G030082P01LogY * q11EdgeS002G030082P01LogY) = N3.frac (152324297804252406121) (1236218429583017567019369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G030082P01LogY ^ 2) = (q11EdgeS002G030082P01LogY * q11EdgeS002G030082P01LogY) := pow_two q11EdgeS002G030082P01LogY
  have hBridge8 : (q11EdgeS002G030082P01LogY ^ 2) = N3.frac (152324297804252406121) (1236218429583017567019369) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G030082P01LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G030082P01LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G030082P01LogH5_exact : hsum (q11EdgeS002G030082P01LogY ^ 2) 5 1 = q11EdgeS002G030082P01LogH5 := by
  have hBridge1 : q11EdgeS002G030082P01LogY = N3.frac (12341973011) (1111853600787) := rfl
  have hInt2 : (1111853600787 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1111853600787 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1236218429583017567019369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (12341973011 : Int) * (12341973011 : Int) * (1236218429583017567019369 : Int) = (152324297804252406121 : Int) * 1111853600787 * 1111853600787 := rfl
  have hBridge6 : (q11EdgeS002G030082P01LogY * q11EdgeS002G030082P01LogY) = N3.frac (152324297804252406121) (1236218429583017567019369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G030082P01LogY ^ 2) = (q11EdgeS002G030082P01LogY * q11EdgeS002G030082P01LogY) := pow_two q11EdgeS002G030082P01LogY
  have hBridge8 : (q11EdgeS002G030082P01LogY ^ 2) = N3.frac (152324297804252406121) (1236218429583017567019369) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G030082P01LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G030082P01LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (1236218429583017567019369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (152324297804252406121 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1236218429583017567019369 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G030082P01LogY ^ 2) * q11EdgeS002G030082P01LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G030082P01LogY ^ 2) * q11EdgeS002G030082P01LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G030082P01LogY ^ 2) * q11EdgeS002G030082P01LogH6)) = q11EdgeS002G030082P01LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G030082P01LogY ^ 2) 5 0 q11EdgeS002G030082P01LogH6 q11EdgeS002G030082P01LogH5 q11EdgeS002G030082P01LogH6_exact hBridge32
theorem q11EdgeS002G030082P01LogH4_exact : hsum (q11EdgeS002G030082P01LogY ^ 2) 4 2 = q11EdgeS002G030082P01LogH4 := by
  have hBridge1 : q11EdgeS002G030082P01LogY = N3.frac (12341973011) (1111853600787) := rfl
  have hInt2 : (1111853600787 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1111853600787 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1236218429583017567019369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (12341973011 : Int) * (12341973011 : Int) * (1236218429583017567019369 : Int) = (152324297804252406121 : Int) * 1111853600787 * 1111853600787 := rfl
  have hBridge6 : (q11EdgeS002G030082P01LogY * q11EdgeS002G030082P01LogY) = N3.frac (152324297804252406121) (1236218429583017567019369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G030082P01LogY ^ 2) = (q11EdgeS002G030082P01LogY * q11EdgeS002G030082P01LogY) := pow_two q11EdgeS002G030082P01LogY
  have hBridge8 : (q11EdgeS002G030082P01LogY ^ 2) = N3.frac (152324297804252406121) (1236218429583017567019369) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G030082P01LogH4 = N3.frac (167898440050536191467508) (1510933636157021470801451) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G030082P01LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (1236218429583017567019369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (13598402725413193237213059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (152324297804252406121 : Int) * (1 : Int) * (13598402725413193237213059 : Int) = (152324297804252406121 : Int) * 1236218429583017567019369 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G030082P01LogY ^ 2) * q11EdgeS002G030082P01LogH5) = N3.frac (152324297804252406121) (13598402725413193237213059) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (13598402725413193237213059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1510933636157021470801451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 13598402725413193237213059 + (152324297804252406121 : Int) * 9) * (1510933636157021470801451 : Int) = (167898440050536191467508 : Int) * 9 * 13598402725413193237213059 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G030082P01LogY ^ 2) * q11EdgeS002G030082P01LogH5)) = N3.frac (167898440050536191467508) (1510933636157021470801451) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1510933636157021470801451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1510933636157021470801451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (167898440050536191467508 : Int) * 1510933636157021470801451 = (167898440050536191467508 : Int) * 1510933636157021470801451 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G030082P01LogY ^ 2) * q11EdgeS002G030082P01LogH5)) = q11EdgeS002G030082P01LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G030082P01LogY ^ 2) 4 1 q11EdgeS002G030082P01LogH5 q11EdgeS002G030082P01LogH4 q11EdgeS002G030082P01LogH5_exact hBridge32
theorem q11EdgeS002G030082P01LogH3_exact : hsum (q11EdgeS002G030082P01LogY ^ 2) 3 3 = q11EdgeS002G030082P01LogH3 := by
  have hBridge1 : q11EdgeS002G030082P01LogY = N3.frac (12341973011) (1111853600787) := rfl
  have hInt2 : (1111853600787 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1111853600787 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1236218429583017567019369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (12341973011 : Int) * (12341973011 : Int) * (1236218429583017567019369 : Int) = (152324297804252406121 : Int) * 1111853600787 * 1111853600787 := rfl
  have hBridge6 : (q11EdgeS002G030082P01LogY * q11EdgeS002G030082P01LogY) = N3.frac (152324297804252406121) (1236218429583017567019369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G030082P01LogY ^ 2) = (q11EdgeS002G030082P01LogY * q11EdgeS002G030082P01LogY) := pow_two q11EdgeS002G030082P01LogY
  have hBridge8 : (q11EdgeS002G030082P01LogY ^ 2) = N3.frac (152324297804252406121) (1236218429583017567019369) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G030082P01LogH3 = N3.frac (1868023031978073423493064949927488526970613019695) (13074908048259340727034040013288394956703692130933) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G030082P01LogH4 = N3.frac (167898440050536191467508) (1510933636157021470801451) := rfl
  have hInt19 : (1236218429583017567019369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1510933636157021470801451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1867844006894191532433434287612627850957670304419 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (152324297804252406121 : Int) * (167898440050536191467508 : Int) * (1867844006894191532433434287612627850957670304419 : Int) = (25575011983127294232951759265810858991816468 : Int) * 1236218429583017567019369 * 1510933636157021470801451 := rfl
  have hBridge23 : ((q11EdgeS002G030082P01LogY ^ 2) * q11EdgeS002G030082P01LogH4) = N3.frac (25575011983127294232951759265810858991816468) (1867844006894191532433434287612627850957670304419) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1867844006894191532433434287612627850957670304419 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (13074908048259340727034040013288394956703692130933 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1867844006894191532433434287612627850957670304419 + (25575011983127294232951759265810858991816468 : Int) * 7) * (13074908048259340727034040013288394956703692130933 : Int) = (1868023031978073423493064949927488526970613019695 : Int) * 7 * 1867844006894191532433434287612627850957670304419 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G030082P01LogY ^ 2) * q11EdgeS002G030082P01LogH4)) = N3.frac (1868023031978073423493064949927488526970613019695) (13074908048259340727034040013288394956703692130933) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (13074908048259340727034040013288394956703692130933 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (13074908048259340727034040013288394956703692130933 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1868023031978073423493064949927488526970613019695 : Int) * 13074908048259340727034040013288394956703692130933 = (1868023031978073423493064949927488526970613019695 : Int) * 13074908048259340727034040013288394956703692130933 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G030082P01LogY ^ 2) * q11EdgeS002G030082P01LogH4)) = q11EdgeS002G030082P01LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G030082P01LogY ^ 2) 3 2 q11EdgeS002G030082P01LogH4 q11EdgeS002G030082P01LogH3 q11EdgeS002G030082P01LogH4_exact hBridge32
theorem q11EdgeS002G030082P01LogH2_exact : hsum (q11EdgeS002G030082P01LogY ^ 2) 2 4 = q11EdgeS002G030082P01LogH2 := by
  have hBridge1 : q11EdgeS002G030082P01LogY = N3.frac (12341973011) (1111853600787) := rfl
  have hInt2 : (1111853600787 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1111853600787 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1236218429583017567019369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (12341973011 : Int) * (12341973011 : Int) * (1236218429583017567019369 : Int) = (152324297804252406121 : Int) * 1111853600787 * 1111853600787 := rfl
  have hBridge6 : (q11EdgeS002G030082P01LogY * q11EdgeS002G030082P01LogY) = N3.frac (152324297804252406121) (1236218429583017567019369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G030082P01LogY ^ 2) = (q11EdgeS002G030082P01LogY * q11EdgeS002G030082P01LogY) := pow_two q11EdgeS002G030082P01LogY
  have hBridge8 : (q11EdgeS002G030082P01LogY ^ 2) = N3.frac (152324297804252406121) (1236218429583017567019369) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G030082P01LogH2 = N3.frac (16164865020844660610306894962835807773504643708612389540034812279452806752) (80817211471807597287239330422183255212888656613057477061334984564475206385) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G030082P01LogH3 = N3.frac (1868023031978073423493064949927488526970613019695) (13074908048259340727034040013288394956703692130933) := rfl
  have hInt19 : (1236218429583017567019369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (13074908048259340727034040013288394956703692130933 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (16163442294361519457447866084436651042577731322611495412266996912895041277 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (152324297804252406121 : Int) * (1868023031978073423493064949927488526970613019695 : Int) * (16163442294361519457447866084436651042577731322611495412266996912895041277 : Int) = (284545296628230571805775679831346185382477200178825553563073311553095 : Int) * 1236218429583017567019369 * 13074908048259340727034040013288394956703692130933 := rfl
  have hBridge23 : ((q11EdgeS002G030082P01LogY ^ 2) * q11EdgeS002G030082P01LogH3) = N3.frac (284545296628230571805775679831346185382477200178825553563073311553095) (16163442294361519457447866084436651042577731322611495412266996912895041277) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (16163442294361519457447866084436651042577731322611495412266996912895041277 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (80817211471807597287239330422183255212888656613057477061334984564475206385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 16163442294361519457447866084436651042577731322611495412266996912895041277 + (284545296628230571805775679831346185382477200178825553563073311553095 : Int) * 5) * (80817211471807597287239330422183255212888656613057477061334984564475206385 : Int) = (16164865020844660610306894962835807773504643708612389540034812279452806752 : Int) * 5 * 16163442294361519457447866084436651042577731322611495412266996912895041277 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G030082P01LogY ^ 2) * q11EdgeS002G030082P01LogH3)) = N3.frac (16164865020844660610306894962835807773504643708612389540034812279452806752) (80817211471807597287239330422183255212888656613057477061334984564475206385) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (80817211471807597287239330422183255212888656613057477061334984564475206385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (80817211471807597287239330422183255212888656613057477061334984564475206385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (16164865020844660610306894962835807773504643708612389540034812279452806752 : Int) * 80817211471807597287239330422183255212888656613057477061334984564475206385 = (16164865020844660610306894962835807773504643708612389540034812279452806752 : Int) * 80817211471807597287239330422183255212888656613057477061334984564475206385 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G030082P01LogY ^ 2) * q11EdgeS002G030082P01LogH3)) = q11EdgeS002G030082P01LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G030082P01LogY ^ 2) 2 3 q11EdgeS002G030082P01LogH3 q11EdgeS002G030082P01LogH2 q11EdgeS002G030082P01LogH3_exact hBridge32
theorem q11EdgeS002G030082P01LogH1_exact : hsum (q11EdgeS002G030082P01LogY ^ 2) 1 5 = q11EdgeS002G030082P01LogH1 := by
  have hBridge1 : q11EdgeS002G030082P01LogY = N3.frac (12341973011) (1111853600787) := rfl
  have hInt2 : (1111853600787 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1111853600787 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1236218429583017567019369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (12341973011 : Int) * (12341973011 : Int) * (1236218429583017567019369 : Int) = (152324297804252406121 : Int) * 1111853600787 * 1111853600787 := rfl
  have hBridge6 : (q11EdgeS002G030082P01LogY * q11EdgeS002G030082P01LogY) = N3.frac (152324297804252406121) (1236218429583017567019369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G030082P01LogY ^ 2) = (q11EdgeS002G030082P01LogY * q11EdgeS002G030082P01LogY) := pow_two q11EdgeS002G030082P01LogY
  have hBridge8 : (q11EdgeS002G030082P01LogY ^ 2) = N3.frac (152324297804252406121) (1236218429583017567019369) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G030082P01LogH1 = N3.frac (33305037718032273922954227373526017235048349511161132357287175081377362810793479709635191357419347) (99907726248956619714278769833042806430690178503420054270128742358430931592679355939434885567471065) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G030082P01LogH2 = N3.frac (16164865020844660610306894962835807773504643708612389540034812279452806752) (80817211471807597287239330422183255212888656613057477061334984564475206385) := rfl
  have hInt19 : (1236218429583017567019369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (80817211471807597287239330422183255212888656613057477061334984564475206385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (99907726248956619714278769833042806430690178503420054270128742358430931592679355939434885567471065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (152324297804252406121 : Int) * (16164865020844660610306894962835807773504643708612389540034812279452806752 : Int) * (99907726248956619714278769833042806430690178503420054270128742358430931592679355939434885567471065 : Int) = (2462301713400684861304095845081758151623343354447600577594295233718946567027729823562834928992 : Int) * 1236218429583017567019369 * 80817211471807597287239330422183255212888656613057477061334984564475206385 := rfl
  have hBridge23 : ((q11EdgeS002G030082P01LogY ^ 2) * q11EdgeS002G030082P01LogH2) = N3.frac (2462301713400684861304095845081758151623343354447600577594295233718946567027729823562834928992) (99907726248956619714278769833042806430690178503420054270128742358430931592679355939434885567471065) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (99907726248956619714278769833042806430690178503420054270128742358430931592679355939434885567471065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (99907726248956619714278769833042806430690178503420054270128742358430931592679355939434885567471065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 99907726248956619714278769833042806430690178503420054270128742358430931592679355939434885567471065 + (2462301713400684861304095845081758151623343354447600577594295233718946567027729823562834928992 : Int) * 3) * (99907726248956619714278769833042806430690178503420054270128742358430931592679355939434885567471065 : Int) = (33305037718032273922954227373526017235048349511161132357287175081377362810793479709635191357419347 : Int) * 3 * 99907726248956619714278769833042806430690178503420054270128742358430931592679355939434885567471065 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G030082P01LogY ^ 2) * q11EdgeS002G030082P01LogH2)) = N3.frac (33305037718032273922954227373526017235048349511161132357287175081377362810793479709635191357419347) (99907726248956619714278769833042806430690178503420054270128742358430931592679355939434885567471065) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (99907726248956619714278769833042806430690178503420054270128742358430931592679355939434885567471065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (99907726248956619714278769833042806430690178503420054270128742358430931592679355939434885567471065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (33305037718032273922954227373526017235048349511161132357287175081377362810793479709635191357419347 : Int) * 99907726248956619714278769833042806430690178503420054270128742358430931592679355939434885567471065 = (33305037718032273922954227373526017235048349511161132357287175081377362810793479709635191357419347 : Int) * 99907726248956619714278769833042806430690178503420054270128742358430931592679355939434885567471065 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G030082P01LogY ^ 2) * q11EdgeS002G030082P01LogH2)) = q11EdgeS002G030082P01LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G030082P01LogY ^ 2) 1 4 q11EdgeS002G030082P01LogH2 q11EdgeS002G030082P01LogH1 q11EdgeS002G030082P01LogH2_exact hBridge32
theorem q11EdgeS002G030082P01LogH0_exact : hsum (q11EdgeS002G030082P01LogY ^ 2) 0 6 = q11EdgeS002G030082P01LogH0 := by
  have hBridge1 : q11EdgeS002G030082P01LogY = N3.frac (12341973011) (1111853600787) := rfl
  have hInt2 : (1111853600787 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1111853600787 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1236218429583017567019369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (12341973011 : Int) * (12341973011 : Int) * (1236218429583017567019369 : Int) = (152324297804252406121 : Int) * 1111853600787 * 1111853600787 := rfl
  have hBridge6 : (q11EdgeS002G030082P01LogY * q11EdgeS002G030082P01LogY) = N3.frac (152324297804252406121) (1236218429583017567019369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G030082P01LogY ^ 2) = (q11EdgeS002G030082P01LogY * q11EdgeS002G030082P01LogY) := pow_two q11EdgeS002G030082P01LogY
  have hBridge8 : (q11EdgeS002G030082P01LogY ^ 2) = N3.frac (152324297804252406121) (1236218429583017567019369) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G030082P01LogH0 = N3.frac (123512845613178918203509270725435774178682634005374038400375163629710674220038149384456131393344457933760508790685148680972) (123507772446695174796439967175135854770558388560196658736528994793096404336248908585627815208968786260918193957755202057985) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G030082P01LogH1 = N3.frac (33305037718032273922954227373526017235048349511161132357287175081377362810793479709635191357419347) (99907726248956619714278769833042806430690178503420054270128742358430931592679355939434885567471065) := rfl
  have hInt19 : (1236218429583017567019369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (99907726248956619714278769833042806430690178503420054270128742358430931592679355939434885567471065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (123507772446695174796439967175135854770558388560196658736528994793096404336248908585627815208968786260918193957755202057985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (152324297804252406121 : Int) * (33305037718032273922954227373526017235048349511161132357287175081377362810793479709635191357419347 : Int) * (123507772446695174796439967175135854770558388560196658736528994793096404336248908585627815208968786260918193957755202057985 : Int) = (5073166483743407069303550299919408124245445177379663846168836614269883789240798828316184375671672842314832929946622987 : Int) * 1236218429583017567019369 * 99907726248956619714278769833042806430690178503420054270128742358430931592679355939434885567471065 := rfl
  have hBridge23 : ((q11EdgeS002G030082P01LogY ^ 2) * q11EdgeS002G030082P01LogH1) = N3.frac (5073166483743407069303550299919408124245445177379663846168836614269883789240798828316184375671672842314832929946622987) (123507772446695174796439967175135854770558388560196658736528994793096404336248908585627815208968786260918193957755202057985) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (123507772446695174796439967175135854770558388560196658736528994793096404336248908585627815208968786260918193957755202057985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (123507772446695174796439967175135854770558388560196658736528994793096404336248908585627815208968786260918193957755202057985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 123507772446695174796439967175135854770558388560196658736528994793096404336248908585627815208968786260918193957755202057985 + (5073166483743407069303550299919408124245445177379663846168836614269883789240798828316184375671672842314832929946622987 : Int) * 1) * (123507772446695174796439967175135854770558388560196658736528994793096404336248908585627815208968786260918193957755202057985 : Int) = (123512845613178918203509270725435774178682634005374038400375163629710674220038149384456131393344457933760508790685148680972 : Int) * 1 * 123507772446695174796439967175135854770558388560196658736528994793096404336248908585627815208968786260918193957755202057985 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G030082P01LogY ^ 2) * q11EdgeS002G030082P01LogH1)) = N3.frac (123512845613178918203509270725435774178682634005374038400375163629710674220038149384456131393344457933760508790685148680972) (123507772446695174796439967175135854770558388560196658736528994793096404336248908585627815208968786260918193957755202057985) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (123507772446695174796439967175135854770558388560196658736528994793096404336248908585627815208968786260918193957755202057985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (123507772446695174796439967175135854770558388560196658736528994793096404336248908585627815208968786260918193957755202057985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (123512845613178918203509270725435774178682634005374038400375163629710674220038149384456131393344457933760508790685148680972 : Int) * 123507772446695174796439967175135854770558388560196658736528994793096404336248908585627815208968786260918193957755202057985 = (123512845613178918203509270725435774178682634005374038400375163629710674220038149384456131393344457933760508790685148680972 : Int) * 123507772446695174796439967175135854770558388560196658736528994793096404336248908585627815208968786260918193957755202057985 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G030082P01LogY ^ 2) * q11EdgeS002G030082P01LogH1)) = q11EdgeS002G030082P01LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G030082P01LogY ^ 2) 0 5 q11EdgeS002G030082P01LogH1 q11EdgeS002G030082P01LogH0 q11EdgeS002G030082P01LogH1_exact hBridge32
theorem q11EdgeS002G030082P01LogP0_exact : (q11EdgeS002G030082P01LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G030082P01LogP0 := by
  have hBridge1 : q11EdgeS002G030082P01LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G030082P01LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G030082P01LogP1_exact : (q11EdgeS002G030082P01LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G030082P01LogP1 := by
  have hBridge1 : q11EdgeS002G030082P01LogP1 = N3.frac (152324297804252406121) (1236218429583017567019369) := rfl
  have hBridge2 : q11EdgeS002G030082P01LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G030082P01LogY = N3.frac (12341973011) (1111853600787) := rfl
  have hInt4 : (1111853600787 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1111853600787 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1236218429583017567019369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (12341973011 : Int) * (12341973011 : Int) * (1236218429583017567019369 : Int) = (152324297804252406121 : Int) * 1111853600787 * 1111853600787 := rfl
  have hBridge8 : (q11EdgeS002G030082P01LogY * q11EdgeS002G030082P01LogY) = N3.frac (152324297804252406121) (1236218429583017567019369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G030082P01LogY ^ 2) = (q11EdgeS002G030082P01LogY * q11EdgeS002G030082P01LogY) := pow_two q11EdgeS002G030082P01LogY
  have hBridge10 : (q11EdgeS002G030082P01LogY ^ 2) = N3.frac (152324297804252406121) (1236218429583017567019369) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1236218429583017567019369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1236218429583017567019369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (152324297804252406121 : Int) * (1236218429583017567019369 : Int) = (152324297804252406121 : Int) * 1 * 1236218429583017567019369 := rfl
  have hBridge15 : (q11EdgeS002G030082P01LogP0 * (q11EdgeS002G030082P01LogY ^ 2)) = N3.frac (152324297804252406121) (1236218429583017567019369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1236218429583017567019369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1236218429583017567019369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (152324297804252406121 : Int) * 1236218429583017567019369 = (152324297804252406121 : Int) * 1236218429583017567019369 := rfl
  have hBridge19 : (q11EdgeS002G030082P01LogP0 * (q11EdgeS002G030082P01LogY ^ 2)) = q11EdgeS002G030082P01LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G030082P01LogY ^ 2) 0 q11EdgeS002G030082P01LogP0 q11EdgeS002G030082P01LogP1 q11EdgeS002G030082P01LogP0_exact hBridge19
theorem q11EdgeS002G030082P01LogP2_exact : (q11EdgeS002G030082P01LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G030082P01LogP2 := by
  have hBridge1 : q11EdgeS002G030082P01LogP2 = N3.frac (23202691701558574392701576625417918266641) (1528236005640702162900082598955786423510821158161) := rfl
  have hBridge2 : q11EdgeS002G030082P01LogP1 = N3.frac (152324297804252406121) (1236218429583017567019369) := rfl
  have hBridge3 : q11EdgeS002G030082P01LogY = N3.frac (12341973011) (1111853600787) := rfl
  have hInt4 : (1111853600787 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1111853600787 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1236218429583017567019369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (12341973011 : Int) * (12341973011 : Int) * (1236218429583017567019369 : Int) = (152324297804252406121 : Int) * 1111853600787 * 1111853600787 := rfl
  have hBridge8 : (q11EdgeS002G030082P01LogY * q11EdgeS002G030082P01LogY) = N3.frac (152324297804252406121) (1236218429583017567019369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G030082P01LogY ^ 2) = (q11EdgeS002G030082P01LogY * q11EdgeS002G030082P01LogY) := pow_two q11EdgeS002G030082P01LogY
  have hBridge10 : (q11EdgeS002G030082P01LogY ^ 2) = N3.frac (152324297804252406121) (1236218429583017567019369) := hBridge9.trans hBridge8
  have hInt11 : (1236218429583017567019369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1236218429583017567019369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1528236005640702162900082598955786423510821158161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (152324297804252406121 : Int) * (152324297804252406121 : Int) * (1528236005640702162900082598955786423510821158161 : Int) = (23202691701558574392701576625417918266641 : Int) * 1236218429583017567019369 * 1236218429583017567019369 := rfl
  have hBridge15 : (q11EdgeS002G030082P01LogP1 * (q11EdgeS002G030082P01LogY ^ 2)) = N3.frac (23202691701558574392701576625417918266641) (1528236005640702162900082598955786423510821158161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1528236005640702162900082598955786423510821158161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1528236005640702162900082598955786423510821158161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (23202691701558574392701576625417918266641 : Int) * 1528236005640702162900082598955786423510821158161 = (23202691701558574392701576625417918266641 : Int) * 1528236005640702162900082598955786423510821158161 := rfl
  have hBridge19 : (q11EdgeS002G030082P01LogP1 * (q11EdgeS002G030082P01LogY ^ 2)) = q11EdgeS002G030082P01LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G030082P01LogY ^ 2) 1 q11EdgeS002G030082P01LogP1 q11EdgeS002G030082P01LogP2 q11EdgeS002G030082P01LogP1_exact hBridge19
theorem q11EdgeS002G030082P01LogP3_exact : (q11EdgeS002G030082P01LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G030082P01LogP3 := by
  have hBridge1 : q11EdgeS002G030082P01LogP3 = N3.frac (3534333720608464278152712691407236073672161169509941898509561) (1889233514925372404117283048830257914067527037707837126109129509299420409) := rfl
  have hBridge2 : q11EdgeS002G030082P01LogP2 = N3.frac (23202691701558574392701576625417918266641) (1528236005640702162900082598955786423510821158161) := rfl
  have hBridge3 : q11EdgeS002G030082P01LogY = N3.frac (12341973011) (1111853600787) := rfl
  have hInt4 : (1111853600787 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1111853600787 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1236218429583017567019369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (12341973011 : Int) * (12341973011 : Int) * (1236218429583017567019369 : Int) = (152324297804252406121 : Int) * 1111853600787 * 1111853600787 := rfl
  have hBridge8 : (q11EdgeS002G030082P01LogY * q11EdgeS002G030082P01LogY) = N3.frac (152324297804252406121) (1236218429583017567019369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G030082P01LogY ^ 2) = (q11EdgeS002G030082P01LogY * q11EdgeS002G030082P01LogY) := pow_two q11EdgeS002G030082P01LogY
  have hBridge10 : (q11EdgeS002G030082P01LogY ^ 2) = N3.frac (152324297804252406121) (1236218429583017567019369) := hBridge9.trans hBridge8
  have hInt11 : (1528236005640702162900082598955786423510821158161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1236218429583017567019369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1889233514925372404117283048830257914067527037707837126109129509299420409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (23202691701558574392701576625417918266641 : Int) * (152324297804252406121 : Int) * (1889233514925372404117283048830257914067527037707837126109129509299420409 : Int) = (3534333720608464278152712691407236073672161169509941898509561 : Int) * 1528236005640702162900082598955786423510821158161 * 1236218429583017567019369 := rfl
  have hBridge15 : (q11EdgeS002G030082P01LogP2 * (q11EdgeS002G030082P01LogY ^ 2)) = N3.frac (3534333720608464278152712691407236073672161169509941898509561) (1889233514925372404117283048830257914067527037707837126109129509299420409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1889233514925372404117283048830257914067527037707837126109129509299420409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1889233514925372404117283048830257914067527037707837126109129509299420409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3534333720608464278152712691407236073672161169509941898509561 : Int) * 1889233514925372404117283048830257914067527037707837126109129509299420409 = (3534333720608464278152712691407236073672161169509941898509561 : Int) * 1889233514925372404117283048830257914067527037707837126109129509299420409 := rfl
  have hBridge19 : (q11EdgeS002G030082P01LogP2 * (q11EdgeS002G030082P01LogY ^ 2)) = q11EdgeS002G030082P01LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G030082P01LogY ^ 2) 2 q11EdgeS002G030082P01LogP2 q11EdgeS002G030082P01LogP3 q11EdgeS002G030082P01LogP2_exact hBridge19
theorem q11EdgeS002G030082P01LogP4_exact : (q11EdgeS002G030082P01LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G030082P01LogP4 := by
  have hBridge1 : q11EdgeS002G030082P01LogP4 = N3.frac (538364902197575132253167979224581770782635532337404174913790341410842217973422881) (2335505288936648253061062151941260410068082094885144125795217353833450348919777151830945376901921) := rfl
  have hBridge2 : q11EdgeS002G030082P01LogP3 = N3.frac (3534333720608464278152712691407236073672161169509941898509561) (1889233514925372404117283048830257914067527037707837126109129509299420409) := rfl
  have hBridge3 : q11EdgeS002G030082P01LogY = N3.frac (12341973011) (1111853600787) := rfl
  have hInt4 : (1111853600787 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1111853600787 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1236218429583017567019369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (12341973011 : Int) * (12341973011 : Int) * (1236218429583017567019369 : Int) = (152324297804252406121 : Int) * 1111853600787 * 1111853600787 := rfl
  have hBridge8 : (q11EdgeS002G030082P01LogY * q11EdgeS002G030082P01LogY) = N3.frac (152324297804252406121) (1236218429583017567019369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G030082P01LogY ^ 2) = (q11EdgeS002G030082P01LogY * q11EdgeS002G030082P01LogY) := pow_two q11EdgeS002G030082P01LogY
  have hBridge10 : (q11EdgeS002G030082P01LogY ^ 2) = N3.frac (152324297804252406121) (1236218429583017567019369) := hBridge9.trans hBridge8
  have hInt11 : (1889233514925372404117283048830257914067527037707837126109129509299420409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1236218429583017567019369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2335505288936648253061062151941260410068082094885144125795217353833450348919777151830945376901921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3534333720608464278152712691407236073672161169509941898509561 : Int) * (152324297804252406121 : Int) * (2335505288936648253061062151941260410068082094885144125795217353833450348919777151830945376901921 : Int) = (538364902197575132253167979224581770782635532337404174913790341410842217973422881 : Int) * 1889233514925372404117283048830257914067527037707837126109129509299420409 * 1236218429583017567019369 := rfl
  have hBridge15 : (q11EdgeS002G030082P01LogP3 * (q11EdgeS002G030082P01LogY ^ 2)) = N3.frac (538364902197575132253167979224581770782635532337404174913790341410842217973422881) (2335505288936648253061062151941260410068082094885144125795217353833450348919777151830945376901921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2335505288936648253061062151941260410068082094885144125795217353833450348919777151830945376901921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2335505288936648253061062151941260410068082094885144125795217353833450348919777151830945376901921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (538364902197575132253167979224581770782635532337404174913790341410842217973422881 : Int) * 2335505288936648253061062151941260410068082094885144125795217353833450348919777151830945376901921 = (538364902197575132253167979224581770782635532337404174913790341410842217973422881 : Int) * 2335505288936648253061062151941260410068082094885144125795217353833450348919777151830945376901921 := rfl
  have hBridge19 : (q11EdgeS002G030082P01LogP3 * (q11EdgeS002G030082P01LogY ^ 2)) = q11EdgeS002G030082P01LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G030082P01LogY ^ 2) 3 q11EdgeS002G030082P01LogP3 q11EdgeS002G030082P01LogP4 q11EdgeS002G030082P01LogP3_exact hBridge19
theorem q11EdgeS002G030082P01LogP5_exact : (q11EdgeS002G030082P01LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G030082P01LogP5 := by
  have hBridge1 : q11EdgeS002G030082P01LogP5 = N3.frac (82006055689700655088642479104580162769641326252365381916755160242483158854522324634253361474485854601) (2887194680572094995241453778120058942688377914394207606827950527630825036431792668235455420469400198307178560051420307849) := rfl
  have hBridge2 : q11EdgeS002G030082P01LogP4 = N3.frac (538364902197575132253167979224581770782635532337404174913790341410842217973422881) (2335505288936648253061062151941260410068082094885144125795217353833450348919777151830945376901921) := rfl
  have hBridge3 : q11EdgeS002G030082P01LogY = N3.frac (12341973011) (1111853600787) := rfl
  have hInt4 : (1111853600787 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1111853600787 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1236218429583017567019369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (12341973011 : Int) * (12341973011 : Int) * (1236218429583017567019369 : Int) = (152324297804252406121 : Int) * 1111853600787 * 1111853600787 := rfl
  have hBridge8 : (q11EdgeS002G030082P01LogY * q11EdgeS002G030082P01LogY) = N3.frac (152324297804252406121) (1236218429583017567019369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G030082P01LogY ^ 2) = (q11EdgeS002G030082P01LogY * q11EdgeS002G030082P01LogY) := pow_two q11EdgeS002G030082P01LogY
  have hBridge10 : (q11EdgeS002G030082P01LogY ^ 2) = N3.frac (152324297804252406121) (1236218429583017567019369) := hBridge9.trans hBridge8
  have hInt11 : (2335505288936648253061062151941260410068082094885144125795217353833450348919777151830945376901921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1236218429583017567019369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2887194680572094995241453778120058942688377914394207606827950527630825036431792668235455420469400198307178560051420307849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (538364902197575132253167979224581770782635532337404174913790341410842217973422881 : Int) * (152324297804252406121 : Int) * (2887194680572094995241453778120058942688377914394207606827950527630825036431792668235455420469400198307178560051420307849 : Int) = (82006055689700655088642479104580162769641326252365381916755160242483158854522324634253361474485854601 : Int) * 2335505288936648253061062151941260410068082094885144125795217353833450348919777151830945376901921 * 1236218429583017567019369 := rfl
  have hBridge15 : (q11EdgeS002G030082P01LogP4 * (q11EdgeS002G030082P01LogY ^ 2)) = N3.frac (82006055689700655088642479104580162769641326252365381916755160242483158854522324634253361474485854601) (2887194680572094995241453778120058942688377914394207606827950527630825036431792668235455420469400198307178560051420307849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2887194680572094995241453778120058942688377914394207606827950527630825036431792668235455420469400198307178560051420307849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2887194680572094995241453778120058942688377914394207606827950527630825036431792668235455420469400198307178560051420307849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (82006055689700655088642479104580162769641326252365381916755160242483158854522324634253361474485854601 : Int) * 2887194680572094995241453778120058942688377914394207606827950527630825036431792668235455420469400198307178560051420307849 = (82006055689700655088642479104580162769641326252365381916755160242483158854522324634253361474485854601 : Int) * 2887194680572094995241453778120058942688377914394207606827950527630825036431792668235455420469400198307178560051420307849 := rfl
  have hBridge19 : (q11EdgeS002G030082P01LogP4 * (q11EdgeS002G030082P01LogY ^ 2)) = q11EdgeS002G030082P01LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G030082P01LogY ^ 2) 4 q11EdgeS002G030082P01LogP4 q11EdgeS002G030082P01LogP5 q11EdgeS002G030082P01LogP4_exact hBridge19
theorem q11EdgeS002G030082P01LogP6_exact : (q11EdgeS002G030082P01LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G030082P01LogP6 := by
  have hBridge1 : q11EdgeS002G030082P01LogP6 = N3.frac (12491514848630070031751412327212999133420249462549061478228664379254037256714436683288671195696478498729153411233208412721) (3569203273917277314434559531250243706742973898781881766900275064207125329863918958692584475005937150293672976534689547344541353527150943325727281) := rfl
  have hBridge2 : q11EdgeS002G030082P01LogP5 = N3.frac (82006055689700655088642479104580162769641326252365381916755160242483158854522324634253361474485854601) (2887194680572094995241453778120058942688377914394207606827950527630825036431792668235455420469400198307178560051420307849) := rfl
  have hBridge3 : q11EdgeS002G030082P01LogY = N3.frac (12341973011) (1111853600787) := rfl
  have hInt4 : (1111853600787 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1111853600787 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1236218429583017567019369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (12341973011 : Int) * (12341973011 : Int) * (1236218429583017567019369 : Int) = (152324297804252406121 : Int) * 1111853600787 * 1111853600787 := rfl
  have hBridge8 : (q11EdgeS002G030082P01LogY * q11EdgeS002G030082P01LogY) = N3.frac (152324297804252406121) (1236218429583017567019369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G030082P01LogY ^ 2) = (q11EdgeS002G030082P01LogY * q11EdgeS002G030082P01LogY) := pow_two q11EdgeS002G030082P01LogY
  have hBridge10 : (q11EdgeS002G030082P01LogY ^ 2) = N3.frac (152324297804252406121) (1236218429583017567019369) := hBridge9.trans hBridge8
  have hInt11 : (2887194680572094995241453778120058942688377914394207606827950527630825036431792668235455420469400198307178560051420307849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1236218429583017567019369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3569203273917277314434559531250243706742973898781881766900275064207125329863918958692584475005937150293672976534689547344541353527150943325727281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (82006055689700655088642479104580162769641326252365381916755160242483158854522324634253361474485854601 : Int) * (152324297804252406121 : Int) * (3569203273917277314434559531250243706742973898781881766900275064207125329863918958692584475005937150293672976534689547344541353527150943325727281 : Int) = (12491514848630070031751412327212999133420249462549061478228664379254037256714436683288671195696478498729153411233208412721 : Int) * 2887194680572094995241453778120058942688377914394207606827950527630825036431792668235455420469400198307178560051420307849 * 1236218429583017567019369 := rfl
  have hBridge15 : (q11EdgeS002G030082P01LogP5 * (q11EdgeS002G030082P01LogY ^ 2)) = N3.frac (12491514848630070031751412327212999133420249462549061478228664379254037256714436683288671195696478498729153411233208412721) (3569203273917277314434559531250243706742973898781881766900275064207125329863918958692584475005937150293672976534689547344541353527150943325727281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3569203273917277314434559531250243706742973898781881766900275064207125329863918958692584475005937150293672976534689547344541353527150943325727281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3569203273917277314434559531250243706742973898781881766900275064207125329863918958692584475005937150293672976534689547344541353527150943325727281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (12491514848630070031751412327212999133420249462549061478228664379254037256714436683288671195696478498729153411233208412721 : Int) * 3569203273917277314434559531250243706742973898781881766900275064207125329863918958692584475005937150293672976534689547344541353527150943325727281 = (12491514848630070031751412327212999133420249462549061478228664379254037256714436683288671195696478498729153411233208412721 : Int) * 3569203273917277314434559531250243706742973898781881766900275064207125329863918958692584475005937150293672976534689547344541353527150943325727281 := rfl
  have hBridge19 : (q11EdgeS002G030082P01LogP5 * (q11EdgeS002G030082P01LogY ^ 2)) = q11EdgeS002G030082P01LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G030082P01LogY ^ 2) 5 q11EdgeS002G030082P01LogP5 q11EdgeS002G030082P01LogP6 q11EdgeS002G030082P01LogP5_exact hBridge19
def q11EdgeS002G030082P01LogPositive : QI := ⟨((1548657717611 : Rat) / 1099511627776), ((1548657717613 : Rat) / 1099511627776)⟩
theorem q11EdgeS002G030082P01LogPositive_exact : logPos q11EdgeS002G030082P01LogArgument q11EdgeS002G030082P01LogK = q11EdgeS002G030082P01LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G030082P01LogArgument q11EdgeS002G030082P01LogK q11EdgeS002G030082P01LogDown q11EdgeS002G030082P01LogUp q11EdgeS002G030082P01LogY q11EdgeS002G030082P01LogH0 q11EdgeS002G030082P01LogP6 q11EdgeS002G030082P01LogPositive
    q11EdgeS002G030082P01LogDown_exact q11EdgeS002G030082P01LogUp_exact q11EdgeS002G030082P01LogY_exact q11EdgeS002G030082P01LogH0_exact q11EdgeS002G030082P01LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G030082P01LogDown = N3.frac (562097786899) (549755813888) := rfl
  have hBridge5 : q11EdgeS002G030082P01LogUp = N3.frac (1124195573799) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G030082P01LogY = N3.frac (12341973011) (1111853600787) := rfl
  have hBridge7 : q11EdgeS002G030082P01LogH0 = N3.frac (123512845613178918203509270725435774178682634005374038400375163629710674220038149384456131393344457933760508790685148680972) (123507772446695174796439967175135854770558388560196658736528994793096404336248908585627815208968786260918193957755202057985) := rfl
  have hBridge8 : q11EdgeS002G030082P01LogP6 = N3.frac (12491514848630070031751412327212999133420249462549061478228664379254037256714436683288671195696478498729153411233208412721) (3569203273917277314434559531250243706742973898781881766900275064207125329863918958692584475005937150293672976534689547344541353527150943325727281) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (562097786899 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 562097786898 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G030082P01LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (1111853600787 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1111853600786 rfl
  have hInt15 : (0 : Int) * 1111853600787 ≤ (12341973011 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12341973011 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS002G030082P01LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (1111853600787 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (123507772446695174796439967175135854770558388560196658736528994793096404336248908585627815208968786260918193957755202057985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (137322561520039455115600147252354884782554436035282923521055984790733811210480829719629085657115787861290868044770987971651375015634195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (12341973011 : Int) * (123512845613178918203509270725435774178682634005374038400375163629710674220038149384456131393344457933760508790685148680972 : Int) * (137322561520039455115600147252354884782554436035282923521055984790733811210480829719629085657115787861290868044770987971651375015634195 : Int) = (1524392207069663954381888024781620716127191760428717210897507881792597938962324315093343836570127124844897025232264353219078673246692 : Int) * 1111853600787 * 123507772446695174796439967175135854770558388560196658736528994793096404336248908585627815208968786260918193957755202057985 := rfl
  have hBridge21 : (q11EdgeS002G030082P01LogY * q11EdgeS002G030082P01LogH0) = N3.frac (1524392207069663954381888024781620716127191760428717210897507881792597938962324315093343836570127124844897025232264353219078673246692) (137322561520039455115600147252354884782554436035282923521055984790733811210480829719629085657115787861290868044770987971651375015634195) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (137322561520039455115600147252354884782554436035282923521055984790733811210480829719629085657115787861290868044770987971651375015634195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (137322561520039455115600147252354884782554436035282923521055984790733811210480829719629085657115787861290868044770987971651375015634195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (1524392207069663954381888024781620716127191760428717210897507881792597938962324315093343836570127124844897025232264353219078673246692 : Int) * (137322561520039455115600147252354884782554436035282923521055984790733811210480829719629085657115787861290868044770987971651375015634195 : Int) = (3048784414139327908763776049563241432254383520857434421795015763585195877924648630186687673140254249689794050464528706438157346493384 : Int) * 1 * 137322561520039455115600147252354884782554436035282923521055984790733811210480829719629085657115787861290868044770987971651375015634195 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS002G030082P01LogY * q11EdgeS002G030082P01LogH0)) = N3.frac (3048784414139327908763776049563241432254383520857434421795015763585195877924648630186687673140254249689794050464528706438157346493384) (137322561520039455115600147252354884782554436035282923521055984790733811210480829719629085657115787861290868044770987971651375015634195) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (1111853600787 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (3569203273917277314434559531250243706742973898781881766900275064207125329863918958692584475005937150293672976534689547344541353527150943325727281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (3968431512045673860825294225694894317313461601273391315643772621679439919191393438933505562330525223757433893463930730630199418028189519305973642395408970147 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (12341973011 : Int) * (12491514848630070031751412327212999133420249462549061478228664379254037256714436683288671195696478498729153411233208412721 : Int) * (3968431512045673860825294225694894317313461601273391315643772621679439919191393438933505562330525223757433893463930730630199418028189519305973642395408970147 : Int) = (154169939128298074654915844003595536153039106987667772027677939855330396135158056079217134619339036979057009200318842456740731072931 : Int) * 1111853600787 * 3569203273917277314434559531250243706742973898781881766900275064207125329863918958692584475005937150293672976534689547344541353527150943325727281 := rfl
  have hBridge31 : (q11EdgeS002G030082P01LogY * q11EdgeS002G030082P01LogP6) = N3.frac (154169939128298074654915844003595536153039106987667772027677939855330396135158056079217134619339036979057009200318842456740731072931) (3968431512045673860825294225694894317313461601273391315643772621679439919191393438933505562330525223757433893463930730630199418028189519305973642395408970147) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (1111853600787 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1111853600787 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1236218429583017567019369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (12341973011 : Int) * (12341973011 : Int) * (1236218429583017567019369 : Int) = (152324297804252406121 : Int) * 1111853600787 * 1111853600787 := rfl
  have hBridge36 : (q11EdgeS002G030082P01LogY * q11EdgeS002G030082P01LogY) = N3.frac (152324297804252406121) (1236218429583017567019369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS002G030082P01LogY ^ 2) = (q11EdgeS002G030082P01LogY * q11EdgeS002G030082P01LogY) := pow_two q11EdgeS002G030082P01LogY
  have hBridge38 : (q11EdgeS002G030082P01LogY ^ 2) = N3.frac (152324297804252406121) (1236218429583017567019369) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1236218429583017567019369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1236218429583017567019369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 1236218429583017567019369 - (152324297804252406121 : Int) * 1) * (1236218429583017567019369 : Int) = (1236066105285213314613248 : Int) * 1 * 1236218429583017567019369 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS002G030082P01LogY ^ 2)) = N3.frac (1236066105285213314613248) (1236218429583017567019369) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (3968431512045673860825294225694894317313461601273391315643772621679439919191393438933505562330525223757433893463930730630199418028189519305973642395408970147 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (1236218429583017567019369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3967942530059164792364594385108167097156456400419813217866402770073561598438839780393888697899253893600102294425385760203141077079845121139454836206074855424 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (1236066105285213314613248 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (154169939128298074654915844003595536153039106987667772027677939855330396135158056079217134619339036979057009200318842456740731072931 : Int) * 1236218429583017567019369 * (3967942530059164792364594385108167097156456400419813217866402770073561598438839780393888697899253893600102294425385760203141077079845121139454836206074855424 : Int) = (154169939128298074654915844003595536153039106987667772027677939855330396135158056079217134619339036979057009200318842456740731072931 : Int) * 3968431512045673860825294225694894317313461601273391315643772621679439919191393438933505562330525223757433893463930730630199418028189519305973642395408970147 * (1236066105285213314613248 : Int) := rfl
  have hBridge49 : ((q11EdgeS002G030082P01LogY * q11EdgeS002G030082P01LogP6) / ((1 : Rat) - (q11EdgeS002G030082P01LogY ^ 2))) = N3.frac (154169939128298074654915844003595536153039106987667772027677939855330396135158056079217134619339036979057009200318842456740731072931) (3967942530059164792364594385108167097156456400419813217866402770073561598438839780393888697899253893600102294425385760203141077079845121139454836206074855424) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (3967942530059164792364594385108167097156456400419813217866402770073561598438839780393888697899253893600102294425385760203141077079845121139454836206074855424 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (1983971265029582396182297192554083548578228200209906608933201385036780799219419890196944348949626946800051147212692880101570538539922560569727418103037427712 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (154169939128298074654915844003595536153039106987667772027677939855330396135158056079217134619339036979057009200318842456740731072931 : Int) * (1983971265029582396182297192554083548578228200209906608933201385036780799219419890196944348949626946800051147212692880101570538539922560569727418103037427712 : Int) = (154169939128298074654915844003595536153039106987667772027677939855330396135158056079217134619339036979057009200318842456740731072931 : Int) * 1 * 3967942530059164792364594385108167097156456400419813217866402770073561598438839780393888697899253893600102294425385760203141077079845121139454836206074855424 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS002G030082P01LogY * q11EdgeS002G030082P01LogP6) / ((1 : Rat) - (q11EdgeS002G030082P01LogY ^ 2)))) = N3.frac (154169939128298074654915844003595536153039106987667772027677939855330396135158056079217134619339036979057009200318842456740731072931) (1983971265029582396182297192554083548578228200209906608933201385036780799219419890196944348949626946800051147212692880101570538539922560569727418103037427712) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge60 : (q11EdgeS002G030082P01LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS002G030082P01LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS002G030082P01LogK : Rat) = N3.frac (2) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS002G030082P01LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((1124195573799 : Int) * 549755813888 - (562097786899 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge70 : (q11EdgeS002G030082P01LogUp - q11EdgeS002G030082P01LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1124195573798 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (562097786899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 549755813888 * (1124195573798 : Int) = (1 : Int) * 1099511627776 * (562097786899 : Int) := rfl
  have hBridge76 : ((q11EdgeS002G030082P01LogUp - q11EdgeS002G030082P01LogDown) / q11EdgeS002G030082P01LogDown) = N3.frac (1) (1124195573798) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (137322561520039455115600147252354884782554436035282923521055984790733811210480829719629085657115787861290868044770987971651375015634195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (1983971265029582396182297192554083548578228200209906608933201385036780799219419890196944348949626946800051147212692880101570538539922560569727418103037427712 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (69438994276035383866380401739392924200237987007346731312662048476287327972679696156893052213236943138001790152444250803554968848897289619940459633606309969920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((3048784414139327908763776049563241432254383520857434421795015763585195877924648630186687673140254249689794050464528706438157346493384 : Int) * 1983971265029582396182297192554083548578228200209906608933201385036780799219419890196944348949626946800051147212692880101570538539922560569727418103037427712 - (154169939128298074654915844003595536153039106987667772027677939855330396135158056079217134619339036979057009200318842456740731072931 : Int) * 137322561520039455115600147252354884782554436035282923521055984790733811210480829719629085657115787861290868044770987971651375015634195) * (69438994276035383866380401739392924200237987007346731312662048476287327972679696156893052213236943138001790152444250803554968848897289619940459633606309969920 : Int) = (1541658713170688134282354071098639238652006675994703424433084134320558936655129023285655254960210254924851300295719659064044770047886841543122332948619572919 : Int) * 137322561520039455115600147252354884782554436035282923521055984790733811210480829719629085657115787861290868044770987971651375015634195 * 1983971265029582396182297192554083548578228200209906608933201385036780799219419890196944348949626946800051147212692880101570538539922560569727418103037427712 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS002G030082P01LogY * q11EdgeS002G030082P01LogH0)) - ((2 : Rat) * ((q11EdgeS002G030082P01LogY * q11EdgeS002G030082P01LogP6) / ((1 : Rat) - (q11EdgeS002G030082P01LogY ^ 2))))) = N3.frac (1541658713170688134282354071098639238652006675994703424433084134320558936655129023285655254960210254924851300295719659064044770047886841543122332948619572919) (69438994276035383866380401739392924200237987007346731312662048476287327972679696156893052213236943138001790152444250803554968848897289619940459633606309969920) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS002G030082P01LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (69438994276035383866380401739392924200237987007346731312662048476287327972679696156893052213236943138001790152444250803554968848897289619940459633606309969920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (6622218539813555132520713972033779544853018475279496318117337081555111691730470290841393681834883035469225898022103386264321217431763612741514170990592000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((1541658713170688134282354071098639238652006675994703424433084134320558936655129023285655254960210254924851300295719659064044770047886841543122332948619572919 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 69438994276035383866380401739392924200237987007346731312662048476287327972679696156893052213236943138001790152444250803554968848897289619940459633606309969920) * (6622218539813555132520713972033779544853018475279496318117337081555111691730470290841393681834883035469225898022103386264321217431763612741514170990592000000000000000000000 : Int) = (9327368251788606855361971709361527209561129627239048901304613223761415677324938620587992881371131293164675544321062030647121931584221600749998414021030383104766180662244103 : Int) * 69438994276035383866380401739392924200237987007346731312662048476287327972679696156893052213236943138001790152444250803554968848897289619940459633606309969920 * 500000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS002G030082P01LogY * q11EdgeS002G030082P01LogH0)) - ((2 : Rat) * ((q11EdgeS002G030082P01LogY * q11EdgeS002G030082P01LogP6) / ((1 : Rat) - (q11EdgeS002G030082P01LogY ^ 2))))) + ((q11EdgeS002G030082P01LogK : Rat) * L2.lo)) = N3.frac (9327368251788606855361971709361527209561129627239048901304613223761415677324938620587992881371131293164675544321062030647121931584221600749998414021030383104766180662244103) (6622218539813555132520713972033779544853018475279496318117337081555111691730470290841393681834883035469225898022103386264321217431763612741514170990592000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (137322561520039455115600147252354884782554436035282923521055984790733811210480829719629085657115787861290868044770987971651375015634195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1983971265029582396182297192554083548578228200209906608933201385036780799219419890196944348949626946800051147212692880101570538539922560569727418103037427712 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (6312635843275943987852763794490265836385271546122430119332913497844302542970881468808459292112449376181980922949477345777724440808844510903678148509664542720 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((3048784414139327908763776049563241432254383520857434421795015763585195877924648630186687673140254249689794050464528706438157346493384 : Int) * 1983971265029582396182297192554083548578228200209906608933201385036780799219419890196944348949626946800051147212692880101570538539922560569727418103037427712 + (154169939128298074654915844003595536153039106987667772027677939855330396135158056079217134619339036979057009200318842456740731072931 : Int) * 137322561520039455115600147252354884782554436035282923521055984790733811210480829719629085657115787861290868044770987971651375015634195) * (6312635843275943987852763794490265836385271546122430119332913497844302542970881468808459292112449376181980922949477345777724440808844510903678148509664542720 : Int) = (140150792106426194025669532999488929047021138191253061465510440641640733945379178249222284371630883271706985954103910254239391276230078532917664072708607099 : Int) * 137322561520039455115600147252354884782554436035282923521055984790733811210480829719629085657115787861290868044770987971651375015634195 * 1983971265029582396182297192554083548578228200209906608933201385036780799219419890196944348949626946800051147212692880101570538539922560569727418103037427712 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS002G030082P01LogY * q11EdgeS002G030082P01LogH0)) + ((2 : Rat) * ((q11EdgeS002G030082P01LogY * q11EdgeS002G030082P01LogP6) / ((1 : Rat) - (q11EdgeS002G030082P01LogY ^ 2))))) = N3.frac (140150792106426194025669532999488929047021138191253061465510440641640733945379178249222284371630883271706985954103910254239391276230078532917664072708607099) (6312635843275943987852763794490265836385271546122430119332913497844302542970881468808459292112449376181980922949477345777724440808844510903678148509664542720) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (6312635843275943987852763794490265836385271546122430119332913497844302542970881468808459292112449376181980922949477345777724440808844510903678148509664542720 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1124195573798 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (69438994276035383866380401739392924200237987007346731312662048476287327972679696156893052213236943138001790152444250803554968848897289619940459633606309969920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((140150792106426194025669532999488929047021138191253061465510440641640733945379178249222284371630883271706985954103910254239391276230078532917664072708607099 : Int) * 1124195573798 + (1 : Int) * 6312635843275943987852763794490265836385271546122430119332913497844302542970881468808459292112449376181980922949477345777724440808844510903678148509664542720) * (69438994276035383866380401739392924200237987007346731312662048476287327972679696156893052213236943138001790152444250803554968848897289619940459633606309969920 : Int) = (1541658713232455851478974696596245422854016070965075596027539955743684048364133591803718059284760265217335446885056177170296555987105912906460538469829069129 : Int) * 6312635843275943987852763794490265836385271546122430119332913497844302542970881468808459292112449376181980922949477345777724440808844510903678148509664542720 * 1124195573798 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS002G030082P01LogY * q11EdgeS002G030082P01LogH0)) + ((2 : Rat) * ((q11EdgeS002G030082P01LogY * q11EdgeS002G030082P01LogP6) / ((1 : Rat) - (q11EdgeS002G030082P01LogY ^ 2))))) + ((q11EdgeS002G030082P01LogUp - q11EdgeS002G030082P01LogDown) / q11EdgeS002G030082P01LogDown)) = N3.frac (1541658713232455851478974696596245422854016070965075596027539955743684048364133591803718059284760265217335446885056177170296555987105912906460538469829069129) (69438994276035383866380401739392924200237987007346731312662048476287327972679696156893052213236943138001790152444250803554968848897289619940459633606309969920) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS002G030082P01LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (69438994276035383866380401739392924200237987007346731312662048476287327972679696156893052213236943138001790152444250803554968848897289619940459633606309969920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (6622218539813555132520713972033779544853018475279496318117337081555111691730470290841393681834883035469225898022103386264321217431763612741514170990592000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((1541658713232455851478974696596245422854016070965075596027539955743684048364133591803718059284760265217335446885056177170296555987105912906460538469829069129 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 69438994276035383866380401739392924200237987007346731312662048476287327972679696156893052213236943138001790152444250803554968848897289619940459633606309969920) * (6622218539813555132520713972033779544853018475279496318117337081555111691730470290841393681834883035469225898022103386264321217431763612741514170990592000000000000000000000 : Int) = (9327368251794497483922562321205559206472633437973717444166068358671791136455638604706515283206564242479390953696806888853132308156268602871966506292740213908625979023756537 : Int) * 69438994276035383866380401739392924200237987007346731312662048476287327972679696156893052213236943138001790152444250803554968848897289619940459633606309969920 * 250000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS002G030082P01LogY * q11EdgeS002G030082P01LogH0)) + ((2 : Rat) * ((q11EdgeS002G030082P01LogY * q11EdgeS002G030082P01LogP6) / ((1 : Rat) - (q11EdgeS002G030082P01LogY ^ 2))))) + ((q11EdgeS002G030082P01LogUp - q11EdgeS002G030082P01LogDown) / q11EdgeS002G030082P01LogDown)) + ((q11EdgeS002G030082P01LogK : Rat) * L2.hi)) = N3.frac (9327368251794497483922562321205559206472633437973717444166068358671791136455638604706515283206564242479390953696806888853132308156268602871966506292740213908625979023756537) (6622218539813555132520713972033779544853018475279496318117337081555111691730470290841393681834883035469225898022103386264321217431763612741514170990592000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (6622218539813555132520713972033779544853018475279496318117337081555111691730470290841393681834883035469225898022103386264321217431763612741514170990592000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (1548657717611 : Int) * 6622218539813555132520713972033779544853018475279496318117337081555111691730470290841393681834883035469225898022103386264321217431763612741514170990592000000000000000000000 ≤ (9327368251788606855361971709361527209561129627239048901304613223761415677324938620587992881371131293164675544321062030647121931584221600749998414021030383104766180662244103 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1365121981110566738962846127858712632586772822226422465734033812217692403916023124347162649189332499467276676307009495680895035778124075178504350558640043818507354587004928 rfl
  have hInt114 : (9327368251788606855361971709361527209561129627239048901304613223761415677324938620587992881371131293164675544321062030647121931584221600749998414021030383104766180662244103 : Int) * 1099511627776 < ((1548657717611 : Int)+1) * 6622218539813555132520713972033779544853018475279496318117337081555111691730470290841393681834883035469225898022103386264321217431763612741514170990592000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5257096558702988393557867844175066912266245653053073852383303269337419287814447166494231032645550536001949221715093890583426181653639537563009820431951956181492645412995071 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS002G030082P01LogY * q11EdgeS002G030082P01LogH0)) - ((2 : Rat) * ((q11EdgeS002G030082P01LogY * q11EdgeS002G030082P01LogP6) / ((1 : Rat) - (q11EdgeS002G030082P01LogY ^ 2))))) + ((q11EdgeS002G030082P01LogK : Rat) * L2.lo))) = N3.frac (1548657717611) 1099511627776 := root129_rdn_cert (1548657717611 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (6622218539813555132520713972033779544853018475279496318117337081555111691730470290841393681834883035469225898022103386264321217431763612741514170990592000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((1548657717613 : Int)-1) * 6622218539813555132520713972033779544853018475279496318117337081555111691730470290841393681834883035469225898022103386264321217431763612741514170990592000000000000000000000 < (9327368251794497483922562321205559206472633437973717444166068358671791136455638604706515283206564242479390953696806888853132308156268602871966506292740213908625979023756537 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1219718038575791079017538111020292648636186344367486380917301670781882184639467387503821142081692936913491836837686400894708061852423684838031921461481523972181371190771711 rfl
  have hInt118 : (9327368251794497483922562321205559206472633437973717444166068358671791136455638604706515283206564242479390953696806888853132308156268602871966506292740213908625979023756537 : Int) * 1099511627776 ≤ (1548657717613 : Int) * 6622218539813555132520713972033779544853018475279496318117337081555111691730470290841393681834883035469225898022103386264321217431763612741514170990592000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5402500501237764053503175861013486896216832130912009937200035410773229507091002903337572539753190098555734061184416985369613155579339927903482249529110476027818628809228288 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS002G030082P01LogY * q11EdgeS002G030082P01LogH0)) + ((2 : Rat) * ((q11EdgeS002G030082P01LogY * q11EdgeS002G030082P01LogP6) / ((1 : Rat) - (q11EdgeS002G030082P01LogY ^ 2))))) + ((q11EdgeS002G030082P01LogUp - q11EdgeS002G030082P01LogDown) / q11EdgeS002G030082P01LogDown)) + ((q11EdgeS002G030082P01LogK : Rat) * L2.hi))) = N3.frac (1548657717613) 1099511627776 := root129_rup_cert (1548657717613 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS002G030082P01LogPositive.lo = N3.frac (1548657717611) (1099511627776) := rfl
  have hBridge121 : q11EdgeS002G030082P01LogPositive.hi = N3.frac (1548657717613) (1099511627776) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1548657717611 : Int) * 1099511627776 = (1548657717611 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS002G030082P01LogY * q11EdgeS002G030082P01LogH0)) - ((2 : Rat) * ((q11EdgeS002G030082P01LogY * q11EdgeS002G030082P01LogP6) / ((1 : Rat) - (q11EdgeS002G030082P01LogY ^ 2))))) + ((q11EdgeS002G030082P01LogK : Rat) * L2.lo))) = q11EdgeS002G030082P01LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1548657717613 : Int) * 1099511627776 = (1548657717613 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS002G030082P01LogY * q11EdgeS002G030082P01LogH0)) + ((2 : Rat) * ((q11EdgeS002G030082P01LogY * q11EdgeS002G030082P01LogP6) / ((1 : Rat) - (q11EdgeS002G030082P01LogY ^ 2))))) + ((q11EdgeS002G030082P01LogUp - q11EdgeS002G030082P01LogDown) / q11EdgeS002G030082P01LogDown)) + ((q11EdgeS002G030082P01LogK : Rat) * L2.hi))) = q11EdgeS002G030082P01LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS002G030082P01LogValue : QI := ⟨((1548657717611 : Rat) / 1099511627776), ((1548657717613 : Rat) / 1099511627776)⟩
theorem q11EdgeS002G030082P01LogValue_exact : logI q11EdgeS002G030082P01LogArgument = q11EdgeS002G030082P01LogValue := by
  refine q11LogI082_exact q11EdgeS002G030082P01LogArgument q11EdgeS002G030082P01LogK q11EdgeS002G030082P01LogPositive q11EdgeS002G030082P01LogValue q11EdgeS002G030082P01LogK_exact q11EdgeS002G030082P01LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G030082P01LogArgument = N3.frac (101295143696428196338108421730961454570609) (24767751921301621904721737785603506250000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (24767751921301621904721737785603506250000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 24767751921301621904721737785603506249999 rfl
  have hInt7 : (0 : Int) * 24767751921301621904721737785603506250000 < (101295143696428196338108421730961454570609 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 101295143696428196338108421730961454570608 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G030082P01LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G030082P01LogPositive.lo = N3.frac (1548657717611) (1099511627776) := rfl
  have hBridge10 : q11EdgeS002G030082P01LogPositive.hi = N3.frac (1548657717613) (1099511627776) := rfl
  have hBridge11 : q11EdgeS002G030082P01LogValue.lo = N3.frac (1548657717611) (1099511627776) := rfl
  have hBridge12 : q11EdgeS002G030082P01LogValue.hi = N3.frac (1548657717613) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1548657717611 : Int) * 1099511627776 = (1548657717611 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS002G030082P01LogPositive.lo = q11EdgeS002G030082P01LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1548657717613 : Int) * 1099511627776 = (1548657717613 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS002G030082P01LogPositive.hi = q11EdgeS002G030082P01LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G030082P01AtanMagnitude : Rat := ((45259137547311965729 : Rat) / 4342614306250000000)
def q11EdgeS002G030082P01AtanReduced : Rat := ((4342614306250000000 : Rat) / 45259137547311965729)
def q11EdgeS002G030082P01AtanRatio : Rat := ((4342614306250000000 : Rat) / 45259137547311965729)
def q11EdgeS002G030082P01AtanDown : Rat := ((26374535527 : Rat) / 274877906944)
def q11EdgeS002G030082P01AtanUp : Rat := ((105498142109 : Rat) / 1099511627776)
def q11EdgeS002G030082P01AtanIndex : Nat := 0
theorem q11EdgeS002G030082P01AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G030082P01AtanArgument = q11EdgeS002G030082P01AtanMagnitude := by
  have hBridge1 : q11EdgeS002G030082P01AtanArgument = N3.frac (45259137547311965729) (4342614306250000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (4342614306250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4342614306249999999 rfl
  have hInt5 : (0 : Int) * 4342614306250000000 ≤ (45259137547311965729 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 45259137547311965729 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G030082P01AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G030082P01AtanMagnitude = N3.frac (45259137547311965729) (4342614306250000000) := rfl
  have hInt8 : (4342614306250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4342614306250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (45259137547311965729 : Int) * 4342614306250000000 = (45259137547311965729 : Int) * 4342614306250000000 := rfl
  have hBridge11 : q11EdgeS002G030082P01AtanArgument = q11EdgeS002G030082P01AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G030082P01AtanReduced_exact : q11AtanPArg082 q11EdgeS002G030082P01AtanMagnitude = q11EdgeS002G030082P01AtanReduced := by
  have hBridge1 : q11EdgeS002G030082P01AtanMagnitude = N3.frac (45259137547311965729) (4342614306250000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (4342614306250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4342614306249999999 rfl
  have hInt5 : (1 : Int) * 4342614306250000000 < (45259137547311965729 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 40916523241061965728 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G030082P01AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4342614306250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (45259137547311965729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (45259137547311965729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 4342614306250000000 * (45259137547311965729 : Int) = (4342614306250000000 : Int) * 1 * (45259137547311965729 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G030082P01AtanMagnitude) = N3.frac (4342614306250000000) (45259137547311965729) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G030082P01AtanReduced = N3.frac (4342614306250000000) (45259137547311965729) := rfl
  have hInt14 : (45259137547311965729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (45259137547311965729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (4342614306250000000 : Int) * 45259137547311965729 = (4342614306250000000 : Int) * 45259137547311965729 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G030082P01AtanMagnitude) = q11EdgeS002G030082P01AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G030082P01AtanIndex_exact : atIdx q11EdgeS002G030082P01AtanReduced = q11EdgeS002G030082P01AtanIndex := by
  have hBridge1 : q11EdgeS002G030082P01AtanReduced = N3.frac (4342614306250000000) (45259137547311965729) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (45259137547311965729 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 45259137547311965728 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (4342614306250000000 : Int) * 8 < (1 : Int) * 45259137547311965729 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10518223097311965728 rfl
  have hBridge13 : q11EdgeS002G030082P01AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS002G030082P01AtanIndex]
theorem q11EdgeS002G030082P01AtanRatio_exact : (q11EdgeS002G030082P01AtanReduced - (q11EdgeS002G030082P01AtanIndex : Rat) / 4) / (1 + q11EdgeS002G030082P01AtanReduced * ((q11EdgeS002G030082P01AtanIndex : Rat) / 4)) = q11EdgeS002G030082P01AtanRatio := by
  have hBridge1 : q11EdgeS002G030082P01AtanReduced = N3.frac (4342614306250000000) (45259137547311965729) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS002G030082P01AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS002G030082P01AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS002G030082P01AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G030082P01AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (45259137547311965729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (45259137547311965729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((4342614306250000000 : Int) * 1 - (0 : Int) * 45259137547311965729) * (45259137547311965729 : Int) = (4342614306250000000 : Int) * 45259137547311965729 * 1 := rfl
  have hBridge16 : (q11EdgeS002G030082P01AtanReduced - ((q11EdgeS002G030082P01AtanIndex : Rat) / (4 : Rat))) = N3.frac (4342614306250000000) (45259137547311965729) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (45259137547311965729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4342614306250000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 45259137547311965729 * 1 := rfl
  have hBridge22 : (q11EdgeS002G030082P01AtanReduced * ((q11EdgeS002G030082P01AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G030082P01AtanReduced * ((q11EdgeS002G030082P01AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (45259137547311965729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (45259137547311965729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (4342614306250000000 : Int) * 1 * (45259137547311965729 : Int) = (4342614306250000000 : Int) * 45259137547311965729 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G030082P01AtanReduced - ((q11EdgeS002G030082P01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G030082P01AtanReduced * ((q11EdgeS002G030082P01AtanIndex : Rat) / (4 : Rat))))) = N3.frac (4342614306250000000) (45259137547311965729) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G030082P01AtanRatio = N3.frac (4342614306250000000) (45259137547311965729) := rfl
  have hInt35 : (45259137547311965729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (45259137547311965729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (4342614306250000000 : Int) * 45259137547311965729 = (4342614306250000000 : Int) * 45259137547311965729 := rfl
  have hBridge38 : ((q11EdgeS002G030082P01AtanReduced - ((q11EdgeS002G030082P01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G030082P01AtanReduced * ((q11EdgeS002G030082P01AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G030082P01AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G030082P01AtanDown_exact : rdn q11EdgeS002G030082P01AtanRatio = q11EdgeS002G030082P01AtanDown := by
  have hBridge1 : q11EdgeS002G030082P01AtanRatio = N3.frac (4342614306250000000) (45259137547311965729) := rfl
  have hInt2 : 0 < (45259137547311965729 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (105498142108 : Int) * 45259137547311965729 ≤ (4342614306250000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 16446136513132183268 rfl
  have hInt4 : (4342614306250000000 : Int) * 1099511627776 < ((105498142108 : Int)+1) * 45259137547311965729 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 28813001034179782460 rfl
  have hBridge5 : (rdn q11EdgeS002G030082P01AtanRatio) = N3.frac (105498142108) 1099511627776 := root129_rdn_cert (105498142108 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G030082P01AtanDown = N3.frac (26374535527) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (105498142108 : Int) * 274877906944 = (26374535527 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G030082P01AtanRatio) = q11EdgeS002G030082P01AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G030082P01AtanUp_exact : rup q11EdgeS002G030082P01AtanRatio = q11EdgeS002G030082P01AtanUp := by
  have hBridge1 : q11EdgeS002G030082P01AtanRatio = N3.frac (4342614306250000000) (45259137547311965729) := rfl
  have hInt2 : 0 < (45259137547311965729 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((105498142109 : Int)-1) * 45259137547311965729 < (4342614306250000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 16446136513132183267 rfl
  have hInt4 : (4342614306250000000 : Int) * 1099511627776 ≤ (105498142109 : Int) * 45259137547311965729 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 28813001034179782461 rfl
  have hBridge5 : (rup q11EdgeS002G030082P01AtanRatio) = N3.frac (105498142109) 1099511627776 := root129_rup_cert (105498142109 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G030082P01AtanUp = N3.frac (105498142109) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (105498142109 : Int) * 1099511627776 = (105498142109 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G030082P01AtanRatio) = q11EdgeS002G030082P01AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G030082P01AtanH0 : Rat := ((8506954601251782775093716095360530023485816542392416330762922972119090693421208092774180700335048423942684268986035893 : Rat) / (3465 * 2 ^ 380))
def q11EdgeS002G030082P01AtanH1 : Rat := ((37437840709074990929562905823200787324686858349591618900514041254265215871527852186264352120443 : Rat) / (3465 * 2 ^ 304))
def q11EdgeS002G030082P01AtanH2 : Rat := ((296980081944760423425242502415688895602938260344948021560087829293709653 : Rat) / (3465 * 2 ^ 228))
def q11EdgeS002G030082P01AtanH3 : Rat := ((561173507203624664217312625767380818541061576799 : Rat) / (693 * 2 ^ 152))
def q11EdgeS002G030082P01AtanH4 : Rat := ((824875955866672691100935 : Rat) / (99 * 2 ^ 76))
def q11EdgeS002G030082P01AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G030082P01AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G030082P01AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G030082P01AtanP1 : Rat := ((695616124264985167729 : Rat) / (1 * 2 ^ 76))
def q11EdgeS002G030082P01AtanP2 : Rat := ((483881792337439286656490863908366263017441 : Rat) / (1 * 2 ^ 152))
def q11EdgeS002G030082P01AtanP3 : Rat := ((336595976988163914572858590534373574231871399510725533037361489 : Rat) / (1 * 2 ^ 228))
def q11EdgeS002G030082P01AtanP4 : Rat := ((234141588955692717550954247498458195478950173501884066856190920071436800986270188481 : Rat) / (1 * 2 ^ 304))
def q11EdgeS002G030082P01AtanP5 : Rat := ((162872664638604224139580374855837619292485566878392382498090793977487071290205159099272666164750228729649 : Rat) / (1 * 2 ^ 380))
def q11EdgeS002G030082P01AtanP6 : Rat := ((113296851724616571523731842845759439844477258100897422713029807928834612855399386573203377775411397542603243767793154860297121 : Rat) / (1 * 2 ^ 456))
theorem q11EdgeS002G030082P01AtanH6_exact : hsum (-q11EdgeS002G030082P01AtanDown ^ 2) 6 0 = q11EdgeS002G030082P01AtanH6 := by
  have hBridge1 : q11EdgeS002G030082P01AtanDown = N3.frac (26374535527) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (26374535527 : Int) * (26374535527 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (695616124264985167729 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G030082P01AtanDown * q11EdgeS002G030082P01AtanDown) = N3.frac (695616124264985167729) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G030082P01AtanDown ^ 2) = (q11EdgeS002G030082P01AtanDown * q11EdgeS002G030082P01AtanDown) := pow_two q11EdgeS002G030082P01AtanDown
  have hBridge8 : (q11EdgeS002G030082P01AtanDown ^ 2) = N3.frac (695616124264985167729) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G030082P01AtanDown ^ 2)) = N3.frac (-695616124264985167729) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (695616124264985167729) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G030082P01AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G030082P01AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G030082P01AtanH5_exact : hsum (-q11EdgeS002G030082P01AtanDown ^ 2) 5 1 = q11EdgeS002G030082P01AtanH5 := by
  have hBridge1 : q11EdgeS002G030082P01AtanDown = N3.frac (26374535527) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (26374535527 : Int) * (26374535527 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (695616124264985167729 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G030082P01AtanDown * q11EdgeS002G030082P01AtanDown) = N3.frac (695616124264985167729) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G030082P01AtanDown ^ 2) = (q11EdgeS002G030082P01AtanDown * q11EdgeS002G030082P01AtanDown) := pow_two q11EdgeS002G030082P01AtanDown
  have hBridge8 : (q11EdgeS002G030082P01AtanDown ^ 2) = N3.frac (695616124264985167729) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G030082P01AtanDown ^ 2)) = N3.frac (-695616124264985167729) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (695616124264985167729) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G030082P01AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G030082P01AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-695616124264985167729 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G030082P01AtanDown ^ 2)) * q11EdgeS002G030082P01AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G030082P01AtanDown ^ 2)) * q11EdgeS002G030082P01AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G030082P01AtanDown ^ 2)) * q11EdgeS002G030082P01AtanH6)) = q11EdgeS002G030082P01AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G030082P01AtanDown ^ 2) 5 0 q11EdgeS002G030082P01AtanH6 q11EdgeS002G030082P01AtanH5 q11EdgeS002G030082P01AtanH6_exact hBridge33
private theorem root158SharedFracBridge_9f16caf0fcbaa6c2 : q11EdgeS002G030082P01AtanH4 = N3.frac (824875955866672691100935) (((99 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS002G030082P01AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G030082P01AtanH4_exact : hsum (-q11EdgeS002G030082P01AtanDown ^ 2) 4 2 = q11EdgeS002G030082P01AtanH4 := by
  have hBridge1 : q11EdgeS002G030082P01AtanDown = N3.frac (26374535527) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (26374535527 : Int) * (26374535527 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (695616124264985167729 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G030082P01AtanDown * q11EdgeS002G030082P01AtanDown) = N3.frac (695616124264985167729) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G030082P01AtanDown ^ 2) = (q11EdgeS002G030082P01AtanDown * q11EdgeS002G030082P01AtanDown) := pow_two q11EdgeS002G030082P01AtanDown
  have hBridge8 : (q11EdgeS002G030082P01AtanDown ^ 2) = N3.frac (695616124264985167729) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G030082P01AtanDown ^ 2)) = N3.frac (-695616124264985167729) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (695616124264985167729) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G030082P01AtanH4 = N3.frac (824875955866672691100935) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_9f16caf0fcbaa6c2
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G030082P01AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-695616124264985167729 : Int) * (1 : Int) * (((11 * 2 ^ 76 : Nat) : Int) : Int) = (-695616124264985167729 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G030082P01AtanDown ^ 2)) * q11EdgeS002G030082P01AtanH5) = N3.frac (-695616124264985167729) (((11 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 76 : Nat) : Int) + (-695616124264985167729 : Int) * 9) * (((99 * 2 ^ 76 : Nat) : Int) : Int) = (824875955866672691100935 : Int) * 9 * ((11 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G030082P01AtanDown ^ 2)) * q11EdgeS002G030082P01AtanH5)) = N3.frac (824875955866672691100935) (((99 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (824875955866672691100935 : Int) * ((99 * 2 ^ 76 : Nat) : Int) = (824875955866672691100935 : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G030082P01AtanDown ^ 2)) * q11EdgeS002G030082P01AtanH5)) = q11EdgeS002G030082P01AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G030082P01AtanDown ^ 2) 4 1 q11EdgeS002G030082P01AtanH5 q11EdgeS002G030082P01AtanH4 q11EdgeS002G030082P01AtanH5_exact hBridge33
private theorem root158SharedFracBridge_6f378f5011dabd47 : q11EdgeS002G030082P01AtanH3 = N3.frac (561173507203624664217312625767380818541061576799) (((693 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS002G030082P01AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G030082P01AtanH3_exact : hsum (-q11EdgeS002G030082P01AtanDown ^ 2) 3 3 = q11EdgeS002G030082P01AtanH3 := by
  have hBridge1 : q11EdgeS002G030082P01AtanDown = N3.frac (26374535527) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (26374535527 : Int) * (26374535527 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (695616124264985167729 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G030082P01AtanDown * q11EdgeS002G030082P01AtanDown) = N3.frac (695616124264985167729) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G030082P01AtanDown ^ 2) = (q11EdgeS002G030082P01AtanDown * q11EdgeS002G030082P01AtanDown) := pow_two q11EdgeS002G030082P01AtanDown
  have hBridge8 : (q11EdgeS002G030082P01AtanDown ^ 2) = N3.frac (695616124264985167729) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G030082P01AtanDown ^ 2)) = N3.frac (-695616124264985167729) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (695616124264985167729) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G030082P01AtanH3 = N3.frac (561173507203624664217312625767380818541061576799) (((693 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_6f378f5011dabd47
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G030082P01AtanH4 = N3.frac (824875955866672691100935) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_9f16caf0fcbaa6c2
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-695616124264985167729 : Int) * (824875955866672691100935 : Int) * (((99 * 2 ^ 152 : Nat) : Int) : Int) = (-573797015419349811681231162088465066643726615 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G030082P01AtanDown ^ 2)) * q11EdgeS002G030082P01AtanH4) = N3.frac (-573797015419349811681231162088465066643726615) (((99 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 152 : Nat) : Int) + (-573797015419349811681231162088465066643726615 : Int) * 7) * (((693 * 2 ^ 152 : Nat) : Int) : Int) = (561173507203624664217312625767380818541061576799 : Int) * 7 * ((99 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G030082P01AtanDown ^ 2)) * q11EdgeS002G030082P01AtanH4)) = N3.frac (561173507203624664217312625767380818541061576799) (((693 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (561173507203624664217312625767380818541061576799 : Int) * ((693 * 2 ^ 152 : Nat) : Int) = (561173507203624664217312625767380818541061576799 : Int) * ((693 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G030082P01AtanDown ^ 2)) * q11EdgeS002G030082P01AtanH4)) = q11EdgeS002G030082P01AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G030082P01AtanDown ^ 2) 3 2 q11EdgeS002G030082P01AtanH4 q11EdgeS002G030082P01AtanH3 q11EdgeS002G030082P01AtanH4_exact hBridge33
private theorem root158SharedFracBridge_fe333a12c1495350 : q11EdgeS002G030082P01AtanH2 = N3.frac (296980081944760423425242502415688895602938260344948021560087829293709653) (((3465 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS002G030082P01AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G030082P01AtanH2_exact : hsum (-q11EdgeS002G030082P01AtanDown ^ 2) 2 4 = q11EdgeS002G030082P01AtanH2 := by
  have hBridge1 : q11EdgeS002G030082P01AtanDown = N3.frac (26374535527) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (26374535527 : Int) * (26374535527 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (695616124264985167729 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G030082P01AtanDown * q11EdgeS002G030082P01AtanDown) = N3.frac (695616124264985167729) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G030082P01AtanDown ^ 2) = (q11EdgeS002G030082P01AtanDown * q11EdgeS002G030082P01AtanDown) := pow_two q11EdgeS002G030082P01AtanDown
  have hBridge8 : (q11EdgeS002G030082P01AtanDown ^ 2) = N3.frac (695616124264985167729) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G030082P01AtanDown ^ 2)) = N3.frac (-695616124264985167729) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (695616124264985167729) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G030082P01AtanH2 = N3.frac (296980081944760423425242502415688895602938260344948021560087829293709653) (((3465 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_fe333a12c1495350
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G030082P01AtanH3 = N3.frac (561173507203624664217312625767380818541061576799) (((693 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_6f378f5011dabd47
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-695616124264985167729 : Int) * (561173507203624664217312625767380818541061576799 : Int) * (((693 * 2 ^ 228 : Nat) : Int) : Int) = (-390361340121174123605072173836953861270079402436369222077800229919471 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((693 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G030082P01AtanDown ^ 2)) * q11EdgeS002G030082P01AtanH3) = N3.frac (-390361340121174123605072173836953861270079402436369222077800229919471) (((693 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 228 : Nat) : Int) + (-390361340121174123605072173836953861270079402436369222077800229919471 : Int) * 5) * (((3465 * 2 ^ 228 : Nat) : Int) : Int) = (296980081944760423425242502415688895602938260344948021560087829293709653 : Int) * 5 * ((693 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G030082P01AtanDown ^ 2)) * q11EdgeS002G030082P01AtanH3)) = N3.frac (296980081944760423425242502415688895602938260344948021560087829293709653) (((3465 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (296980081944760423425242502415688895602938260344948021560087829293709653 : Int) * ((3465 * 2 ^ 228 : Nat) : Int) = (296980081944760423425242502415688895602938260344948021560087829293709653 : Int) * ((3465 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G030082P01AtanDown ^ 2)) * q11EdgeS002G030082P01AtanH3)) = q11EdgeS002G030082P01AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G030082P01AtanDown ^ 2) 2 3 q11EdgeS002G030082P01AtanH3 q11EdgeS002G030082P01AtanH2 q11EdgeS002G030082P01AtanH3_exact hBridge33
private theorem root158SharedFracBridge_e5900fd3d593614c : q11EdgeS002G030082P01AtanH1 = N3.frac (37437840709074990929562905823200787324686858349591618900514041254265215871527852186264352120443) (((3465 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS002G030082P01AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G030082P01AtanH1_exact : hsum (-q11EdgeS002G030082P01AtanDown ^ 2) 1 5 = q11EdgeS002G030082P01AtanH1 := by
  have hBridge1 : q11EdgeS002G030082P01AtanDown = N3.frac (26374535527) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (26374535527 : Int) * (26374535527 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (695616124264985167729 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G030082P01AtanDown * q11EdgeS002G030082P01AtanDown) = N3.frac (695616124264985167729) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G030082P01AtanDown ^ 2) = (q11EdgeS002G030082P01AtanDown * q11EdgeS002G030082P01AtanDown) := pow_two q11EdgeS002G030082P01AtanDown
  have hBridge8 : (q11EdgeS002G030082P01AtanDown ^ 2) = N3.frac (695616124264985167729) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G030082P01AtanDown ^ 2)) = N3.frac (-695616124264985167729) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (695616124264985167729) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G030082P01AtanH1 = N3.frac (37437840709074990929562905823200787324686858349591618900514041254265215871527852186264352120443) (((3465 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_e5900fd3d593614c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G030082P01AtanH2 = N3.frac (296980081944760423425242502415688895602938260344948021560087829293709653) (((3465 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_fe333a12c1495350
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-695616124264985167729 : Int) * (296980081944760423425242502415688895602938260344948021560087829293709653 : Int) * (((3465 * 2 ^ 304 : Nat) : Int) : Int) = (-206584133586311944677970498604521091544277565354883011241834249803750548098610144004831388037 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((3465 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G030082P01AtanDown ^ 2)) * q11EdgeS002G030082P01AtanH2) = N3.frac (-206584133586311944677970498604521091544277565354883011241834249803750548098610144004831388037) (((3465 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) + (-206584133586311944677970498604521091544277565354883011241834249803750548098610144004831388037 : Int) * 3) * (((3465 * 2 ^ 304 : Nat) : Int) : Int) = (37437840709074990929562905823200787324686858349591618900514041254265215871527852186264352120443 : Int) * 3 * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G030082P01AtanDown ^ 2)) * q11EdgeS002G030082P01AtanH2)) = N3.frac (37437840709074990929562905823200787324686858349591618900514041254265215871527852186264352120443) (((3465 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (37437840709074990929562905823200787324686858349591618900514041254265215871527852186264352120443 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) = (37437840709074990929562905823200787324686858349591618900514041254265215871527852186264352120443 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G030082P01AtanDown ^ 2)) * q11EdgeS002G030082P01AtanH2)) = q11EdgeS002G030082P01AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G030082P01AtanDown ^ 2) 1 4 q11EdgeS002G030082P01AtanH2 q11EdgeS002G030082P01AtanH1 q11EdgeS002G030082P01AtanH2_exact hBridge33
private theorem root158SharedFracBridge_6a03e881ad9d56a9 : q11EdgeS002G030082P01AtanH0 = N3.frac (8506954601251782775093716095360530023485816542392416330762922972119090693421208092774180700335048423942684268986035893) (((3465 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS002G030082P01AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G030082P01AtanH0_exact : hsum (-q11EdgeS002G030082P01AtanDown ^ 2) 0 6 = q11EdgeS002G030082P01AtanH0 := by
  have hBridge1 : q11EdgeS002G030082P01AtanDown = N3.frac (26374535527) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (26374535527 : Int) * (26374535527 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (695616124264985167729 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G030082P01AtanDown * q11EdgeS002G030082P01AtanDown) = N3.frac (695616124264985167729) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G030082P01AtanDown ^ 2) = (q11EdgeS002G030082P01AtanDown * q11EdgeS002G030082P01AtanDown) := pow_two q11EdgeS002G030082P01AtanDown
  have hBridge8 : (q11EdgeS002G030082P01AtanDown ^ 2) = N3.frac (695616124264985167729) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G030082P01AtanDown ^ 2)) = N3.frac (-695616124264985167729) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (695616124264985167729) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G030082P01AtanH0 = N3.frac (8506954601251782775093716095360530023485816542392416330762922972119090693421208092774180700335048423942684268986035893) (((3465 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_6a03e881ad9d56a9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G030082P01AtanH1 = N3.frac (37437840709074990929562905823200787324686858349591618900514041254265215871527852186264352120443) (((3465 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_e5900fd3d593614c
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-695616124264985167729 : Int) * (37437840709074990929562905823200787324686858349591618900514041254265215871527852186264352120443 : Int) * (((3465 * 2 ^ 380 : Nat) : Int) : Int) = (-26042365654896629315463526326821341176764493367756963264629318237873427718656580260221335488466119519501105164783947 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G030082P01AtanDown ^ 2)) * q11EdgeS002G030082P01AtanH1) = N3.frac (-26042365654896629315463526326821341176764493367756963264629318237873427718656580260221335488466119519501105164783947) (((3465 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) + (-26042365654896629315463526326821341176764493367756963264629318237873427718656580260221335488466119519501105164783947 : Int) * 1) * (((3465 * 2 ^ 380 : Nat) : Int) : Int) = (8506954601251782775093716095360530023485816542392416330762922972119090693421208092774180700335048423942684268986035893 : Int) * 1 * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G030082P01AtanDown ^ 2)) * q11EdgeS002G030082P01AtanH1)) = N3.frac (8506954601251782775093716095360530023485816542392416330762922972119090693421208092774180700335048423942684268986035893) (((3465 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8506954601251782775093716095360530023485816542392416330762922972119090693421208092774180700335048423942684268986035893 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) = (8506954601251782775093716095360530023485816542392416330762922972119090693421208092774180700335048423942684268986035893 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G030082P01AtanDown ^ 2)) * q11EdgeS002G030082P01AtanH1)) = q11EdgeS002G030082P01AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G030082P01AtanDown ^ 2) 0 5 q11EdgeS002G030082P01AtanH1 q11EdgeS002G030082P01AtanH0 q11EdgeS002G030082P01AtanH1_exact hBridge33
theorem q11EdgeS002G030082P01AtanP0_exact : (q11EdgeS002G030082P01AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G030082P01AtanP0 := by
  have hBridge1 : q11EdgeS002G030082P01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G030082P01AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_fbe4fe5e4cdb8149 : q11EdgeS002G030082P01AtanP1 = N3.frac (695616124264985167729) (((1 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS002G030082P01AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G030082P01AtanP1_exact : (q11EdgeS002G030082P01AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G030082P01AtanP1 := by
  have hBridge1 : q11EdgeS002G030082P01AtanP1 = N3.frac (695616124264985167729) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_fbe4fe5e4cdb8149
  have hBridge2 : q11EdgeS002G030082P01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G030082P01AtanDown = N3.frac (26374535527) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (26374535527 : Int) * (26374535527 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (695616124264985167729 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS002G030082P01AtanDown * q11EdgeS002G030082P01AtanDown) = N3.frac (695616124264985167729) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G030082P01AtanDown ^ 2) = (q11EdgeS002G030082P01AtanDown * q11EdgeS002G030082P01AtanDown) := pow_two q11EdgeS002G030082P01AtanDown
  have hBridge10 : (q11EdgeS002G030082P01AtanDown ^ 2) = N3.frac (695616124264985167729) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (695616124264985167729 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (695616124264985167729 : Int) * 1 * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G030082P01AtanP0 * (q11EdgeS002G030082P01AtanDown ^ 2)) = N3.frac (695616124264985167729) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (695616124264985167729 : Int) * ((1 * 2 ^ 76 : Nat) : Int) = (695616124264985167729 : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G030082P01AtanP0 * (q11EdgeS002G030082P01AtanDown ^ 2)) = q11EdgeS002G030082P01AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G030082P01AtanDown ^ 2) 0 q11EdgeS002G030082P01AtanP0 q11EdgeS002G030082P01AtanP1 q11EdgeS002G030082P01AtanP0_exact hBridge19
private theorem root158SharedFracBridge_d7dbf7f57a34f6e6 : q11EdgeS002G030082P01AtanP2 = N3.frac (483881792337439286656490863908366263017441) (((1 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS002G030082P01AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G030082P01AtanP2_exact : (q11EdgeS002G030082P01AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G030082P01AtanP2 := by
  have hBridge1 : q11EdgeS002G030082P01AtanP2 = N3.frac (483881792337439286656490863908366263017441) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_d7dbf7f57a34f6e6
  have hBridge2 : q11EdgeS002G030082P01AtanP1 = N3.frac (695616124264985167729) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_fbe4fe5e4cdb8149
  have hBridge3 : q11EdgeS002G030082P01AtanDown = N3.frac (26374535527) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (26374535527 : Int) * (26374535527 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (695616124264985167729 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS002G030082P01AtanDown * q11EdgeS002G030082P01AtanDown) = N3.frac (695616124264985167729) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G030082P01AtanDown ^ 2) = (q11EdgeS002G030082P01AtanDown * q11EdgeS002G030082P01AtanDown) := pow_two q11EdgeS002G030082P01AtanDown
  have hBridge10 : (q11EdgeS002G030082P01AtanDown ^ 2) = N3.frac (695616124264985167729) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (695616124264985167729 : Int) * (695616124264985167729 : Int) * (((1 * 2 ^ 152 : Nat) : Int) : Int) = (483881792337439286656490863908366263017441 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G030082P01AtanP1 * (q11EdgeS002G030082P01AtanDown ^ 2)) = N3.frac (483881792337439286656490863908366263017441) (((1 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (483881792337439286656490863908366263017441 : Int) * ((1 * 2 ^ 152 : Nat) : Int) = (483881792337439286656490863908366263017441 : Int) * ((1 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G030082P01AtanP1 * (q11EdgeS002G030082P01AtanDown ^ 2)) = q11EdgeS002G030082P01AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G030082P01AtanDown ^ 2) 1 q11EdgeS002G030082P01AtanP1 q11EdgeS002G030082P01AtanP2 q11EdgeS002G030082P01AtanP1_exact hBridge19
private theorem root158SharedFracBridge_a6f26323cb76e77e : q11EdgeS002G030082P01AtanP3 = N3.frac (336595976988163914572858590534373574231871399510725533037361489) (((1 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS002G030082P01AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G030082P01AtanP3_exact : (q11EdgeS002G030082P01AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G030082P01AtanP3 := by
  have hBridge1 : q11EdgeS002G030082P01AtanP3 = N3.frac (336595976988163914572858590534373574231871399510725533037361489) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_a6f26323cb76e77e
  have hBridge2 : q11EdgeS002G030082P01AtanP2 = N3.frac (483881792337439286656490863908366263017441) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_d7dbf7f57a34f6e6
  have hBridge3 : q11EdgeS002G030082P01AtanDown = N3.frac (26374535527) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (26374535527 : Int) * (26374535527 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (695616124264985167729 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS002G030082P01AtanDown * q11EdgeS002G030082P01AtanDown) = N3.frac (695616124264985167729) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G030082P01AtanDown ^ 2) = (q11EdgeS002G030082P01AtanDown * q11EdgeS002G030082P01AtanDown) := pow_two q11EdgeS002G030082P01AtanDown
  have hBridge10 : (q11EdgeS002G030082P01AtanDown ^ 2) = N3.frac (695616124264985167729) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (483881792337439286656490863908366263017441 : Int) * (695616124264985167729 : Int) * (((1 * 2 ^ 228 : Nat) : Int) : Int) = (336595976988163914572858590534373574231871399510725533037361489 : Int) * ((1 * 2 ^ 152 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G030082P01AtanP2 * (q11EdgeS002G030082P01AtanDown ^ 2)) = N3.frac (336595976988163914572858590534373574231871399510725533037361489) (((1 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (336595976988163914572858590534373574231871399510725533037361489 : Int) * ((1 * 2 ^ 228 : Nat) : Int) = (336595976988163914572858590534373574231871399510725533037361489 : Int) * ((1 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G030082P01AtanP2 * (q11EdgeS002G030082P01AtanDown ^ 2)) = q11EdgeS002G030082P01AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G030082P01AtanDown ^ 2) 2 q11EdgeS002G030082P01AtanP2 q11EdgeS002G030082P01AtanP3 q11EdgeS002G030082P01AtanP2_exact hBridge19
private theorem root158SharedFracBridge_a38d366e995a110e : q11EdgeS002G030082P01AtanP4 = N3.frac (234141588955692717550954247498458195478950173501884066856190920071436800986270188481) (((1 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS002G030082P01AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G030082P01AtanP4_exact : (q11EdgeS002G030082P01AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G030082P01AtanP4 := by
  have hBridge1 : q11EdgeS002G030082P01AtanP4 = N3.frac (234141588955692717550954247498458195478950173501884066856190920071436800986270188481) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_a38d366e995a110e
  have hBridge2 : q11EdgeS002G030082P01AtanP3 = N3.frac (336595976988163914572858590534373574231871399510725533037361489) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_a6f26323cb76e77e
  have hBridge3 : q11EdgeS002G030082P01AtanDown = N3.frac (26374535527) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (26374535527 : Int) * (26374535527 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (695616124264985167729 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS002G030082P01AtanDown * q11EdgeS002G030082P01AtanDown) = N3.frac (695616124264985167729) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G030082P01AtanDown ^ 2) = (q11EdgeS002G030082P01AtanDown * q11EdgeS002G030082P01AtanDown) := pow_two q11EdgeS002G030082P01AtanDown
  have hBridge10 : (q11EdgeS002G030082P01AtanDown ^ 2) = N3.frac (695616124264985167729) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (336595976988163914572858590534373574231871399510725533037361489 : Int) * (695616124264985167729 : Int) * (((1 * 2 ^ 304 : Nat) : Int) : Int) = (234141588955692717550954247498458195478950173501884066856190920071436800986270188481 : Int) * ((1 * 2 ^ 228 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G030082P01AtanP3 * (q11EdgeS002G030082P01AtanDown ^ 2)) = N3.frac (234141588955692717550954247498458195478950173501884066856190920071436800986270188481) (((1 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (234141588955692717550954247498458195478950173501884066856190920071436800986270188481 : Int) * ((1 * 2 ^ 304 : Nat) : Int) = (234141588955692717550954247498458195478950173501884066856190920071436800986270188481 : Int) * ((1 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G030082P01AtanP3 * (q11EdgeS002G030082P01AtanDown ^ 2)) = q11EdgeS002G030082P01AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G030082P01AtanDown ^ 2) 3 q11EdgeS002G030082P01AtanP3 q11EdgeS002G030082P01AtanP4 q11EdgeS002G030082P01AtanP3_exact hBridge19
private theorem root158SharedFracBridge_91be6b4df01cd8b1 : q11EdgeS002G030082P01AtanP5 = N3.frac (162872664638604224139580374855837619292485566878392382498090793977487071290205159099272666164750228729649) (((1 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS002G030082P01AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G030082P01AtanP5_exact : (q11EdgeS002G030082P01AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G030082P01AtanP5 := by
  have hBridge1 : q11EdgeS002G030082P01AtanP5 = N3.frac (162872664638604224139580374855837619292485566878392382498090793977487071290205159099272666164750228729649) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_91be6b4df01cd8b1
  have hBridge2 : q11EdgeS002G030082P01AtanP4 = N3.frac (234141588955692717550954247498458195478950173501884066856190920071436800986270188481) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_a38d366e995a110e
  have hBridge3 : q11EdgeS002G030082P01AtanDown = N3.frac (26374535527) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (26374535527 : Int) * (26374535527 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (695616124264985167729 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS002G030082P01AtanDown * q11EdgeS002G030082P01AtanDown) = N3.frac (695616124264985167729) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G030082P01AtanDown ^ 2) = (q11EdgeS002G030082P01AtanDown * q11EdgeS002G030082P01AtanDown) := pow_two q11EdgeS002G030082P01AtanDown
  have hBridge10 : (q11EdgeS002G030082P01AtanDown ^ 2) = N3.frac (695616124264985167729) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (234141588955692717550954247498458195478950173501884066856190920071436800986270188481 : Int) * (695616124264985167729 : Int) * (((1 * 2 ^ 380 : Nat) : Int) : Int) = (162872664638604224139580374855837619292485566878392382498090793977487071290205159099272666164750228729649 : Int) * ((1 * 2 ^ 304 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G030082P01AtanP4 * (q11EdgeS002G030082P01AtanDown ^ 2)) = N3.frac (162872664638604224139580374855837619292485566878392382498090793977487071290205159099272666164750228729649) (((1 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (162872664638604224139580374855837619292485566878392382498090793977487071290205159099272666164750228729649 : Int) * ((1 * 2 ^ 380 : Nat) : Int) = (162872664638604224139580374855837619292485566878392382498090793977487071290205159099272666164750228729649 : Int) * ((1 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G030082P01AtanP4 * (q11EdgeS002G030082P01AtanDown ^ 2)) = q11EdgeS002G030082P01AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G030082P01AtanDown ^ 2) 4 q11EdgeS002G030082P01AtanP4 q11EdgeS002G030082P01AtanP5 q11EdgeS002G030082P01AtanP4_exact hBridge19
private theorem root158SharedFracBridge_59f9f53f0c2c7e1f : q11EdgeS002G030082P01AtanP6 = N3.frac (113296851724616571523731842845759439844477258100897422713029807928834612855399386573203377775411397542603243767793154860297121) (((1 * 2 ^ 456 : Nat) : Int)) := by simp only [q11EdgeS002G030082P01AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G030082P01AtanP6_exact : (q11EdgeS002G030082P01AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G030082P01AtanP6 := by
  have hBridge1 : q11EdgeS002G030082P01AtanP6 = N3.frac (113296851724616571523731842845759439844477258100897422713029807928834612855399386573203377775411397542603243767793154860297121) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_59f9f53f0c2c7e1f
  have hBridge2 : q11EdgeS002G030082P01AtanP5 = N3.frac (162872664638604224139580374855837619292485566878392382498090793977487071290205159099272666164750228729649) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_91be6b4df01cd8b1
  have hBridge3 : q11EdgeS002G030082P01AtanDown = N3.frac (26374535527) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (26374535527 : Int) * (26374535527 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (695616124264985167729 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS002G030082P01AtanDown * q11EdgeS002G030082P01AtanDown) = N3.frac (695616124264985167729) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G030082P01AtanDown ^ 2) = (q11EdgeS002G030082P01AtanDown * q11EdgeS002G030082P01AtanDown) := pow_two q11EdgeS002G030082P01AtanDown
  have hBridge10 : (q11EdgeS002G030082P01AtanDown ^ 2) = N3.frac (695616124264985167729) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (162872664638604224139580374855837619292485566878392382498090793977487071290205159099272666164750228729649 : Int) * (695616124264985167729 : Int) * (((1 * 2 ^ 456 : Nat) : Int) : Int) = (113296851724616571523731842845759439844477258100897422713029807928834612855399386573203377775411397542603243767793154860297121 : Int) * ((1 * 2 ^ 380 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G030082P01AtanP5 * (q11EdgeS002G030082P01AtanDown ^ 2)) = N3.frac (113296851724616571523731842845759439844477258100897422713029807928834612855399386573203377775411397542603243767793154860297121) (((1 * 2 ^ 456 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (113296851724616571523731842845759439844477258100897422713029807928834612855399386573203377775411397542603243767793154860297121 : Int) * ((1 * 2 ^ 456 : Nat) : Int) = (113296851724616571523731842845759439844477258100897422713029807928834612855399386573203377775411397542603243767793154860297121 : Int) * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G030082P01AtanP5 * (q11EdgeS002G030082P01AtanDown ^ 2)) = q11EdgeS002G030082P01AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G030082P01AtanDown ^ 2) 5 q11EdgeS002G030082P01AtanP5 q11EdgeS002G030082P01AtanP6 q11EdgeS002G030082P01AtanP5_exact hBridge19
def q11EdgeS002G030082P01AtanSeries : QI := ⟨((220384962514585150350325709232970029192443073512084289418832493614047516970639014329755818534609050156432889095146862435061597865488807329441172741694593 : Rat) / (45045 * 2 ^ 494)), ((220384962516701247064080521911930575633675647699555108353384531980319497297920446931728492952509856100478788354642163293909186880705500273421634263309183 : Rat) / (45045 * 2 ^ 494))⟩
def q11EdgeS002G030082P01AtanShifted : QI := ⟨((220384962514585150350325709232970029192443073512084289418832493614047516970639014329755818534609050156432889095146862435061597865488807329441172741694593 : Rat) / (45045 * 2 ^ 494)), ((220384962516701247064080521911930575633675647699555108353384531980319497297920446931728492952509856100478788354642163293909186880705500273421634263309183 : Rat) / (45045 * 2 ^ 494))⟩
def q11EdgeS002G030082P01AtanPositive : QI := ⟨((64822760875086811032184521221009024300795521344705742193538312083478487645024093366401027419578505374323167146826217321542532501885941307715193369070995369385137914813 : Rat) / (859165191650390625 * 2 ^ 494)), ((64822760875127172374143031325163635985151437546018918477037709021641963637750593992281299479329328874194219071994195435062843067836364210241989380396378793443824385091 : Rat) / (859165191650390625 * 2 ^ 494))⟩
def q11EdgeS002G030082P01AtanValue : QI := ⟨((810966330091 : Rat) / 549755813888), ((202741582523 : Rat) / 137438953472)⟩
private theorem root158SharedFracBridge_b5e0b6e60e9ea372 : q11EdgeS002G030082P01AtanSeries.lo = N3.frac (220384962514585150350325709232970029192443073512084289418832493614047516970639014329755818534609050156432889095146862435061597865488807329441172741694593) (((45045 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS002G030082P01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_e9e02bdda9e22f3f : q11EdgeS002G030082P01AtanSeries.hi = N3.frac (220384962516701247064080521911930575633675647699555108353384531980319497297920446931728492952509856100478788354642163293909186880705500273421634263309183) (((45045 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS002G030082P01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G030082P01AtanSeries_exact : atser q11EdgeS002G030082P01AtanRatio = q11EdgeS002G030082P01AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G030082P01AtanRatio q11EdgeS002G030082P01AtanDown q11EdgeS002G030082P01AtanUp q11EdgeS002G030082P01AtanH0 q11EdgeS002G030082P01AtanP6 q11EdgeS002G030082P01AtanSeries
    q11EdgeS002G030082P01AtanDown_exact q11EdgeS002G030082P01AtanUp_exact q11EdgeS002G030082P01AtanH0_exact q11EdgeS002G030082P01AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G030082P01AtanDown = N3.frac (26374535527) (274877906944) := rfl
  have hBridge5 : q11EdgeS002G030082P01AtanUp = N3.frac (105498142109) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G030082P01AtanH0 = N3.frac (8506954601251782775093716095360530023485816542392416330762922972119090693421208092774180700335048423942684268986035893) (((3465 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_6a03e881ad9d56a9
  have hBridge7 : q11EdgeS002G030082P01AtanP6 = N3.frac (113296851724616571523731842845759439844477258100897422713029807928834612855399386573203377775411397542603243767793154860297121) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_59f9f53f0c2c7e1f
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt10 : (0 : Int) * 274877906944 ≤ (26374535527 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 26374535527 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS002G030082P01AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (26374535527 : Int) * (8506954601251782775093716095360530023485816542392416330762922972119090693421208092774180700335048423942684268986035893 : Int) * (((3465 * 2 ^ 418 : Nat) : Int) : Int) = (224366976357291263473795865911538018977976812777933086091081694942519387968572718018132540869304475460541683664116227926825670611 : Int) * 274877906944 * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G030082P01AtanDown * q11EdgeS002G030082P01AtanH0) = N3.frac (224366976357291263473795865911538018977976812777933086091081694942519387968572718018132540869304475460541683664116227926825670611) (((3465 * 2 ^ 418 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (26374535527 : Int) * (113296851724616571523731842845759439844477258100897422713029807928834612855399386573203377775411397542603243767793154860297121 : Int) * (((1 * 2 ^ 494 : Nat) : Int) : Int) = (2988151840908150986105602012756663127473784798525667625927541395029034784462022034948959273333990131528109748819101901250319139590317767 : Int) * 274877906944 * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS002G030082P01AtanDown * q11EdgeS002G030082P01AtanP6) = N3.frac (2988151840908150986105602012756663127473784798525667625927541395029034784462022034948959273333990131528109748819101901250319139590317767) (((1 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (2988151840908150986105602012756663127473784798525667625927541395029034784462022034948959273333990131528109748819101901250319139590317767 : Int) * 1 * (((13 * 2 ^ 494 : Nat) : Int) : Int) = (2988151840908150986105602012756663127473784798525667625927541395029034784462022034948959273333990131528109748819101901250319139590317767 : Int) * ((1 * 2 ^ 494 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS002G030082P01AtanDown * q11EdgeS002G030082P01AtanP6) / (13 : Rat)) = N3.frac (2988151840908150986105602012756663127473784798525667625927541395029034784462022034948959273333990131528109748819101901250319139590317767) (((13 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((224366976357291263473795865911538018977976812777933086091081694942519387968572718018132540869304475460541683664116227926825670611 : Int) * ((13 * 2 ^ 494 : Nat) : Int) - (2988151840908150986105602012756663127473784798525667625927541395029034784462022034948959273333990131528109748819101901250319139590317767 : Int) * ((3465 * 2 ^ 418 : Nat) : Int)) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (220384962514585150350325709232970029192443073512084289418832493614047516970639014329755818534609050156432889095146862435061597865488807329441172741694593 : Int) * ((3465 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS002G030082P01AtanDown * q11EdgeS002G030082P01AtanH0) - ((q11EdgeS002G030082P01AtanDown * q11EdgeS002G030082P01AtanP6) / (13 : Rat))) = N3.frac (220384962514585150350325709232970029192443073512084289418832493614047516970639014329755818534609050156432889095146862435061597865488807329441172741694593) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((224366976357291263473795865911538018977976812777933086091081694942519387968572718018132540869304475460541683664116227926825670611 : Int) * ((13 * 2 ^ 494 : Nat) : Int) + (2988151840908150986105602012756663127473784798525667625927541395029034784462022034948959273333990131528109748819101901250319139590317767 : Int) * ((3465 * 2 ^ 418 : Nat) : Int)) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (220384962514605858242583202719303741014391477187557682747486276490695194832506565540812140347311246444197093646758352235620914241664472041078533643819903 : Int) * ((3465 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS002G030082P01AtanDown * q11EdgeS002G030082P01AtanH0) + ((q11EdgeS002G030082P01AtanDown * q11EdgeS002G030082P01AtanP6) / (13 : Rat))) = N3.frac (220384962514605858242583202719303741014391477187557682747486276490695194832506565540812140347311246444197093646758352235620914241664472041078533643819903) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((105498142109 : Int) * 274877906944 - (26374535527 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge43 : (q11EdgeS002G030082P01AtanUp - q11EdgeS002G030082P01AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((220384962514605858242583202719303741014391477187557682747486276490695194832506565540812140347311246444197093646758352235620914241664472041078533643819903 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 494 : Nat) : Int)) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (220384962516701247064080521911930575633675647699555108353384531980319497297920446931728492952509856100478788354642163293909186880705500273421634263309183 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS002G030082P01AtanDown * q11EdgeS002G030082P01AtanH0) + ((q11EdgeS002G030082P01AtanDown * q11EdgeS002G030082P01AtanP6) / (13 : Rat))) + (q11EdgeS002G030082P01AtanUp - q11EdgeS002G030082P01AtanDown)) = N3.frac (220384962516701247064080521911930575633675647699555108353384531980319497297920446931728492952509856100478788354642163293909186880705500273421634263309183) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS002G030082P01AtanSeries.lo = N3.frac (220384962514585150350325709232970029192443073512084289418832493614047516970639014329755818534609050156432889095146862435061597865488807329441172741694593) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_b5e0b6e60e9ea372
  have hBridge52 : q11EdgeS002G030082P01AtanSeries.hi = N3.frac (220384962516701247064080521911930575633675647699555108353384531980319497297920446931728492952509856100478788354642163293909186880705500273421634263309183) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_e9e02bdda9e22f3f
  have hInt53 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (220384962514585150350325709232970029192443073512084289418832493614047516970639014329755818534609050156432889095146862435061597865488807329441172741694593 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) = (220384962514585150350325709232970029192443073512084289418832493614047516970639014329755818534609050156432889095146862435061597865488807329441172741694593 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS002G030082P01AtanDown * q11EdgeS002G030082P01AtanH0) - ((q11EdgeS002G030082P01AtanDown * q11EdgeS002G030082P01AtanP6) / (13 : Rat))) = q11EdgeS002G030082P01AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (220384962516701247064080521911930575633675647699555108353384531980319497297920446931728492952509856100478788354642163293909186880705500273421634263309183 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) = (220384962516701247064080521911930575633675647699555108353384531980319497297920446931728492952509856100478788354642163293909186880705500273421634263309183 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS002G030082P01AtanDown * q11EdgeS002G030082P01AtanH0) + ((q11EdgeS002G030082P01AtanDown * q11EdgeS002G030082P01AtanP6) / (13 : Rat))) + (q11EdgeS002G030082P01AtanUp - q11EdgeS002G030082P01AtanDown)) = q11EdgeS002G030082P01AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_2eee7f0c1ce7b8d7 : q11EdgeS002G030082P01AtanShifted.lo = N3.frac (220384962514585150350325709232970029192443073512084289418832493614047516970639014329755818534609050156432889095146862435061597865488807329441172741694593) (((45045 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS002G030082P01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_a1904cf5d3a20304 : q11EdgeS002G030082P01AtanShifted.hi = N3.frac (220384962516701247064080521911930575633675647699555108353384531980319497297920446931728492952509856100478788354642163293909186880705500273421634263309183) (((45045 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS002G030082P01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G030082P01AtanShifted_exact : atanS q11EdgeS002G030082P01AtanReduced = q11EdgeS002G030082P01AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G030082P01AtanReduced q11EdgeS002G030082P01AtanRatio q11EdgeS002G030082P01AtanIndex q11EdgeS002G030082P01AtanSeries q11EdgeS002G030082P01AtanShifted
    q11EdgeS002G030082P01AtanIndex_exact q11EdgeS002G030082P01AtanRatio_exact q11EdgeS002G030082P01AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G030082P01AtanSeries.lo = N3.frac (220384962514585150350325709232970029192443073512084289418832493614047516970639014329755818534609050156432889095146862435061597865488807329441172741694593) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_b5e0b6e60e9ea372
  have hBridge5 : q11EdgeS002G030082P01AtanSeries.hi = N3.frac (220384962516701247064080521911930575633675647699555108353384531980319497297920446931728492952509856100478788354642163293909186880705500273421634263309183) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_e9e02bdda9e22f3f
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) + (220384962514585150350325709232970029192443073512084289418832493614047516970639014329755818534609050156432889095146862435061597865488807329441172741694593 : Int) * 1) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (220384962514585150350325709232970029192443073512084289418832493614047516970639014329755818534609050156432889095146862435061597865488807329441172741694593 : Int) * 1 * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS002G030082P01AtanSeries.lo) = N3.frac (220384962514585150350325709232970029192443073512084289418832493614047516970639014329755818534609050156432889095146862435061597865488807329441172741694593) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) + (220384962516701247064080521911930575633675647699555108353384531980319497297920446931728492952509856100478788354642163293909186880705500273421634263309183 : Int) * 1) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (220384962516701247064080521911930575633675647699555108353384531980319497297920446931728492952509856100478788354642163293909186880705500273421634263309183 : Int) * 1 * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS002G030082P01AtanSeries.hi) = N3.frac (220384962516701247064080521911930575633675647699555108353384531980319497297920446931728492952509856100478788354642163293909186880705500273421634263309183) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS002G030082P01AtanShifted.lo = N3.frac (220384962514585150350325709232970029192443073512084289418832493614047516970639014329755818534609050156432889095146862435061597865488807329441172741694593) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_2eee7f0c1ce7b8d7
  have hBridge17 : q11EdgeS002G030082P01AtanShifted.hi = N3.frac (220384962516701247064080521911930575633675647699555108353384531980319497297920446931728492952509856100478788354642163293909186880705500273421634263309183) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_a1904cf5d3a20304
  have hInt18 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (220384962514585150350325709232970029192443073512084289418832493614047516970639014329755818534609050156432889095146862435061597865488807329441172741694593 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) = (220384962514585150350325709232970029192443073512084289418832493614047516970639014329755818534609050156432889095146862435061597865488807329441172741694593 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS002G030082P01AtanSeries.lo) = q11EdgeS002G030082P01AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (220384962516701247064080521911930575633675647699555108353384531980319497297920446931728492952509856100478788354642163293909186880705500273421634263309183 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) = (220384962516701247064080521911930575633675647699555108353384531980319497297920446931728492952509856100478788354642163293909186880705500273421634263309183 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS002G030082P01AtanSeries.hi) = q11EdgeS002G030082P01AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS002G030082P01AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_ff65cdc3415afa0e : q11EdgeS002G030082P01AtanPositive.lo = N3.frac (64822760875086811032184521221009024300795521344705742193538312083478487645024093366401027419578505374323167146826217321542532501885941307715193369070995369385137914813) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS002G030082P01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_a592cd89a9aaa363 : q11EdgeS002G030082P01AtanPositive.hi = N3.frac (64822760875127172374143031325163635985151437546018918477037709021641963637750593992281299479329328874194219071994195435062843067836364210241989380396378793443824385091) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS002G030082P01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G030082P01AtanPositive_exact : atanP q11EdgeS002G030082P01AtanMagnitude = q11EdgeS002G030082P01AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G030082P01AtanMagnitude q11EdgeS002G030082P01AtanReduced q11EdgeS002G030082P01AtanShifted q11EdgeS002G030082P01AtanPositive
    q11EdgeS002G030082P01AtanReduced_exact q11EdgeS002G030082P01AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G030082P01AtanMagnitude = N3.frac (45259137547311965729) (4342614306250000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (4342614306250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4342614306249999999 rfl
  have hInt7 : (1 : Int) * 4342614306250000000 < (45259137547311965729 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 40916523241061965728 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G030082P01AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G030082P01AtanShifted.lo = N3.frac (220384962514585150350325709232970029192443073512084289418832493614047516970639014329755818534609050156432889095146862435061597865488807329441172741694593) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_2eee7f0c1ce7b8d7
  have hBridge24 : q11EdgeS002G030082P01AtanShifted.hi = N3.frac (220384962516701247064080521911930575633675647699555108353384531980319497297920446931728492952509856100478788354642163293909186880705500273421634263309183) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_a1904cf5d3a20304
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) - (220384962516701247064080521911930575633675647699555108353384531980319497297920446931728492952509856100478788354642163293909186880705500273421634263309183 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) = (64822760875086811032184521221009024300795521344705742193538312083478487645024093366401027419578505374323167146826217321542532501885941307715193369070995369385137914813 : Int) * 100000000000000000000 * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G030082P01AtanShifted.hi) = N3.frac (64822760875086811032184521221009024300795521344705742193538312083478487645024093366401027419578505374323167146826217321542532501885941307715193369070995369385137914813) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) - (220384962514585150350325709232970029192443073512084289418832493614047516970639014329755818534609050156432889095146862435061597865488807329441172741694593 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) = (64822760875127172374143031325163635985151437546018918477037709021641963637750593992281299479329328874194219071994195435062843067836364210241989380396378793443824385091 : Int) * 200000000000000000000 * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G030082P01AtanShifted.lo) = N3.frac (64822760875127172374143031325163635985151437546018918477037709021641963637750593992281299479329328874194219071994195435062843067836364210241989380396378793443824385091) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G030082P01AtanPositive.lo = N3.frac (64822760875086811032184521221009024300795521344705742193538312083478487645024093366401027419578505374323167146826217321542532501885941307715193369070995369385137914813) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_ff65cdc3415afa0e
  have hBridge46 : q11EdgeS002G030082P01AtanPositive.hi = N3.frac (64822760875127172374143031325163635985151437546018918477037709021641963637750593992281299479329328874194219071994195435062843067836364210241989380396378793443824385091) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_a592cd89a9aaa363
  have hInt47 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (64822760875086811032184521221009024300795521344705742193538312083478487645024093366401027419578505374323167146826217321542532501885941307715193369070995369385137914813 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) = (64822760875086811032184521221009024300795521344705742193538312083478487645024093366401027419578505374323167146826217321542532501885941307715193369070995369385137914813 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G030082P01AtanShifted.hi) = q11EdgeS002G030082P01AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (64822760875127172374143031325163635985151437546018918477037709021641963637750593992281299479329328874194219071994195435062843067836364210241989380396378793443824385091 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) = (64822760875127172374143031325163635985151437546018918477037709021641963637750593992281299479329328874194219071994195435062843067836364210241989380396378793443824385091 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G030082P01AtanShifted.lo) = q11EdgeS002G030082P01AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G030082P01AtanValue_exact : atanI q11EdgeS002G030082P01AtanArgument = q11EdgeS002G030082P01AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G030082P01AtanArgument q11EdgeS002G030082P01AtanMagnitude q11EdgeS002G030082P01AtanPositive q11EdgeS002G030082P01AtanValue
    q11EdgeS002G030082P01AtanMagnitude_exact q11EdgeS002G030082P01AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G030082P01AtanArgument = N3.frac (45259137547311965729) (4342614306250000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (4342614306250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4342614306249999999 rfl
  have hInt7 : (0 : Int) * 4342614306250000000 ≤ (45259137547311965729 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 45259137547311965729 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G030082P01AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G030082P01AtanPositive.lo = N3.frac (64822760875086811032184521221009024300795521344705742193538312083478487645024093366401027419578505374323167146826217321542532501885941307715193369070995369385137914813) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_ff65cdc3415afa0e
  have hBridge10 : q11EdgeS002G030082P01AtanPositive.hi = N3.frac (64822760875127172374143031325163635985151437546018918477037709021641963637750593992281299479329328874194219071994195435062843067836364210241989380396378793443824385091) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_a592cd89a9aaa363
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1621932660182 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) ≤ (64822760875086811032184521221009024300795521344705742193538312083478487645024093366401027419578505374323167146826217321542532501885941307715193369070995369385137914813 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 20521298488500613510165863004273800214903319893673961374020828809724526725782026107921959697952552585908597118756196661430183402631656405738549882011384978296052645888 rfl
  have hInt13 : (64822760875086811032184521221009024300795521344705742193538312083478487645024093366401027419578505374323167146826217321542532501885941307715193369070995369385137914813 : Int) * 1099511627776 < ((1621932660182 : Int)+1) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 23422190089306845884391651750736567360860931148933421591745022829751995141448080879052786680952133614370904166357478753671520992516325097893275423588615021703947354111 rfl
  have hBridge14 : (rdn q11EdgeS002G030082P01AtanPositive.lo) = N3.frac (1621932660182) 1099511627776 := root129_rdn_cert (1621932660182 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1621932660184 : Int)-1) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) < (64822760875127172374143031325163635985151437546018918477037709021641963637750593992281299479329328874194219071994195435062843067836364210241989380396378793443824385091 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 20955574706718366590388741692625969280840033078326555402728881923260244392452644423307492618741494728491253661100905251529765080311740772383184350506226466087675887615 rfl
  have hInt17 : (64822760875127172374143031325163635985151437546018918477037709021641963637750593992281299479329328874194219071994195435062843067836364210241989380396378793443824385091 : Int) * 1099511627776 ≤ (1621932660184 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 22987913871089092804168773062384398294924217964280827563036969716216277474777462563667253760163191471788247624012770163571939314836240731248640955093773533912324112384 rfl
  have hBridge18 : (rup q11EdgeS002G030082P01AtanPositive.hi) = N3.frac (1621932660184) 1099511627776 := root129_rup_cert (1621932660184 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G030082P01AtanValue.lo = N3.frac (810966330091) (549755813888) := rfl
  have hBridge20 : q11EdgeS002G030082P01AtanValue.hi = N3.frac (202741582523) (137438953472) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1621932660182 : Int) * 549755813888 = (810966330091 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G030082P01AtanPositive.lo) = q11EdgeS002G030082P01AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1621932660184 : Int) * 137438953472 = (202741582523 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G030082P01AtanPositive.hi) = q11EdgeS002G030082P01AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G030082P01 : EV := ⟨⟨((-42666808443 : Rat) / 137438953472), ((-341334467541 : Rat) / 1099511627776)⟩, ⟨((1548657717611 : Rat) / 2199023255552), ((1548657717613 : Rat) / 2199023255552)⟩, ⟨((810966330091 : Rat) / 549755813888), ((202741582523 : Rat) / 137438953472)⟩⟩
theorem q11EdgeS002G030082P01AtU_exact : edge q11EdgeS002G030082P01U q11EdgeS002G030082Y = q11EdgeS002G030082P01 := by
  refine q11Edge082_exact q11EdgeS002G030082P01U q11EdgeS002G030082Y q11EdgeS002G030082P01LogArgument q11EdgeS002G030082P01AtanArgument q11EdgeS002G030082P01LogValue q11EdgeS002G030082P01AtanValue q11EdgeS002G030082P01
    q11EdgeS002G030082P01LogArgument_exact q11EdgeS002G030082P01AtanArgument_exact q11EdgeS002G030082P01LogValue_exact q11EdgeS002G030082P01AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G030082P01U = N3.frac (316813962831183760103) (157377736421965422500) := rfl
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
  have hInt17 : 0 < (157377736421965422500 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 157377736421965422499 rfl
  have hInt18 : (0 : Int) * 157377736421965422500 ≤ (316813962831183760103 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 316813962831183760103 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G030082P01U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (62951094568786169 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 62951094568786168 rfl
  have hInt22 : (0 : Int) * 62951094568786169 ≤ (12159320057500000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12159320057500000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G030082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G030082P01LogValue.lo = N3.frac (1548657717611) (1099511627776) := rfl
  have hBridge25 : q11EdgeS002G030082P01LogValue.hi = N3.frac (1548657717613) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1548657717611 : Int) * (2199023255552 : Int) = (1548657717611 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G030082P01LogValue.lo) = N3.frac (1548657717611) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1548657717613 : Int) * (2199023255552 : Int) = (1548657717613 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G030082P01LogValue.hi) = N3.frac (1548657717613) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G030082P01AtanValue.lo = N3.frac (810966330091) (549755813888) := rfl
  have hBridge37 : q11EdgeS002G030082P01AtanValue.hi = N3.frac (202741582523) (137438953472) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1548657717611 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-650365537941 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G030082P01LogValue.lo) - (1 : Rat)) = N3.frac (-650365537941) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (157377736421965422500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (346077302298034967388325150720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (316813962831183760103 : Int) * (-650365537941 : Int) * (346077302298034967388325150720000 : Int) = (-206044883363922805509210688567923 : Int) * 157377736421965422500 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS002G030082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G030082P01LogValue.lo) - (1 : Rat))) = N3.frac (-206044883363922805509210688567923) (346077302298034967388325150720000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (62951094568786169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (1081491569681359273088516096 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (12159320057500000 : Int) * (810966330091 : Int) * (1081491569681359273088516096 : Int) = (308149973857270690632265625 : Int) * 62951094568786169 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS002G030082Y * q11EdgeS002G030082P01AtanValue.lo) = N3.frac (308149973857270690632265625) (1081491569681359273088516096) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (346077302298034967388325150720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (1081491569681359273088516096 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (346077302298034967388325150720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-206044883363922805509210688567923 : Int) * 1081491569681359273088516096 + (308149973857270690632265625 : Int) * 346077302298034967388325150720000) * (346077302298034967388325150720000 : Int) = (-107436891729596184506885688567923 : Int) * 346077302298034967388325150720000 * 1081491569681359273088516096 := rfl
  have hBridge57 : ((q11EdgeS002G030082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G030082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS002G030082Y * q11EdgeS002G030082P01AtanValue.lo)) = N3.frac (-107436891729596184506885688567923) (346077302298034967388325150720000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1548657717613 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-650365537939 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G030082P01LogValue.hi) - (1 : Rat)) = N3.frac (-650365537939) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (157377736421965422500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (346077302298034967388325150720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (316813962831183760103 : Int) * (-650365537939 : Int) * (346077302298034967388325150720000 : Int) = (-206044883363289177583548321047717 : Int) * 157377736421965422500 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS002G030082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G030082P01LogValue.hi) - (1 : Rat))) = N3.frac (-206044883363289177583548321047717) (346077302298034967388325150720000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (62951094568786169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (270372892420339818272129024 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (12159320057500000 : Int) * (202741582523 : Int) * (270372892420339818272129024 : Int) = (77037493464412667346015625 : Int) * 62951094568786169 * 137438953472 := rfl
  have hBridge72 : (q11EdgeS002G030082Y * q11EdgeS002G030082P01AtanValue.hi) = N3.frac (77037493464412667346015625) (270372892420339818272129024) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (346077302298034967388325150720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (270372892420339818272129024 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (346077302298034967388325150720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-206044883363289177583548321047717 : Int) * 270372892420339818272129024 + (77037493464412667346015625 : Int) * 346077302298034967388325150720000) * (346077302298034967388325150720000 : Int) = (-107436891728840963380648321047717 : Int) * 346077302298034967388325150720000 * 270372892420339818272129024 := rfl
  have hBridge77 : ((q11EdgeS002G030082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G030082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS002G030082Y * q11EdgeS002G030082P01AtanValue.hi)) = N3.frac (-107436891728840963380648321047717) (346077302298034967388325150720000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (346077302298034967388325150720000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-341334467544 : Int) * 346077302298034967388325150720000 ≤ (-107436891729596184506885688567923 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 161520328662654285279136162250752 rfl
  have hInt80 : (-107436891729596184506885688567923 : Int) * 1099511627776 < ((-341334467544 : Int)+1) * 346077302298034967388325150720000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 184556973635380682109188988469247 rfl
  have hBridge81 : (rdn ((q11EdgeS002G030082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G030082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS002G030082Y * q11EdgeS002G030082P01AtanValue.lo))) = N3.frac (-341334467544) 1099511627776 := root129_rdn_cert (-341334467544 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (346077302298034967388325150720000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-341334467541 : Int)-1) * 346077302298034967388325150720000 < (-107436891728840963380648321047717 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 299740133906656294801337491652607 rfl
  have hInt84 : (-107436891728840963380648321047717 : Int) * 1099511627776 ≤ (-341334467541 : Int) * 346077302298034967388325150720000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 46337168391378672586987659067392 rfl
  have hBridge85 : (rup ((q11EdgeS002G030082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G030082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS002G030082Y * q11EdgeS002G030082P01AtanValue.hi))) = N3.frac (-341334467541) 1099511627776 := root129_rup_cert (-341334467541 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G030082P01.g.lo = N3.frac (-42666808443) (137438953472) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-341334467544 : Int) * 137438953472 = (-42666808443 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G030082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G030082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS002G030082Y * q11EdgeS002G030082P01AtanValue.lo))) = q11EdgeS002G030082P01.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G030082P01.g.hi = N3.frac (-341334467541) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-341334467541 : Int) * 1099511627776 = (-341334467541 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G030082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G030082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS002G030082Y * q11EdgeS002G030082P01AtanValue.hi))) = q11EdgeS002G030082P01.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G030082P01.l.lo = N3.frac (1548657717611) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1548657717611 : Int) * 2199023255552 = (1548657717611 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G030082P01LogValue.lo) = q11EdgeS002G030082P01.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G030082P01.l.hi = N3.frac (1548657717613) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1548657717613 : Int) * 2199023255552 = (1548657717613 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G030082P01LogValue.hi) = q11EdgeS002G030082P01.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G030082P01.a.lo = N3.frac (810966330091) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (810966330091 : Int) * 549755813888 = (810966330091 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS002G030082P01AtanValue.lo = q11EdgeS002G030082P01.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G030082P01.a.hi = N3.frac (202741582523) (137438953472) := rfl
  have hInt112 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (202741582523 : Int) * 137438953472 = (202741582523 : Int) * 137438953472 := rfl
  have hBridge115 : q11EdgeS002G030082P01AtanValue.hi = q11EdgeS002G030082P01.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G030082P01_exact : edge (q11EdgeS002G030082X - pinnedEdge 1) q11EdgeS002G030082Y = q11EdgeS002G030082P01 := by
  rw [q11EdgeS002G030082P01U_exact]
  exact q11EdgeS002G030082P01AtU_exact

end Li2Lean.P0.Q11Data
end
