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
def q11EdgeS002G030082P05U : Rat := ((238125094620201048853 : Rat) / 157377736421965422500)
def q11EdgeS002G030082P05LogArgument : Rat := ((57627617339509213769351837862361292615609 : Rat) / 24767751921301621904721737785603506250000)
def q11EdgeS002G030082P05AtanArgument : Rat := ((238125094620201048853 : Rat) / 30398300143750000000)
theorem q11EdgeS002G030082P05U_exact : q11EdgeS002G030082X - pinnedEdge 5 = q11EdgeS002G030082P05U := by
  have hBridge1 : q11EdgeS002G030082X = N3.frac (751661227978841587081) (314755472843930845000) := rfl
  have hBridge2 : pinnedEdge 5 = N3.frac (28) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (314755472843930845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (157377736421965422500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((751661227978841587081 : Int) * 32 - (28 : Int) * 314755472843930845000) * (157377736421965422500 : Int) = (238125094620201048853 : Int) * 314755472843930845000 * 32 := rfl
  have hBridge7 : (q11EdgeS002G030082X - pinnedEdge 5) = N3.frac (238125094620201048853) (157377736421965422500) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS002G030082P05U = N3.frac (238125094620201048853) (157377736421965422500) := rfl
  have hInt9 : (157377736421965422500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (157377736421965422500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (238125094620201048853 : Int) * 157377736421965422500 = (238125094620201048853 : Int) * 157377736421965422500 := rfl
  have hBridge12 : (q11EdgeS002G030082X - pinnedEdge 5) = q11EdgeS002G030082P05U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS002G030082P05LogArgument_exact : q11EdgeS002G030082P05U ^ 2 + q11EdgeS002G030082Y ^ 2 = q11EdgeS002G030082P05LogArgument := by
  have hBridge1 : q11EdgeS002G030082P05U = N3.frac (238125094620201048853) (157377736421965422500) := rfl
  have hInt2 : (157377736421965422500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (157377736421965422500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (24767751921301621904721737785603506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (238125094620201048853 : Int) * (238125094620201048853 : Int) * (24767751921301621904721737785603506250000 : Int) = (56703560687879702498687775362361292615609 : Int) * 157377736421965422500 * 157377736421965422500 := rfl
  have hBridge6 : (q11EdgeS002G030082P05U * q11EdgeS002G030082P05U) = N3.frac (56703560687879702498687775362361292615609) (24767751921301621904721737785603506250000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G030082P05U ^ 2) = (q11EdgeS002G030082P05U * q11EdgeS002G030082P05U) := pow_two q11EdgeS002G030082P05U
  have hBridge8 : (q11EdgeS002G030082P05U ^ 2) = N3.frac (56703560687879702498687775362361292615609) (24767751921301621904721737785603506250000) := hBridge7.trans hBridge6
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
  have hInt20 : ((56703560687879702498687775362361292615609 : Int) * 3962840307408259504755478045696561 + (147849064260721803306250000000000 : Int) * 24767751921301621904721737785603506250000) * (24767751921301621904721737785603506250000 : Int) = (57627617339509213769351837862361292615609 : Int) * 24767751921301621904721737785603506250000 * 3962840307408259504755478045696561 := rfl
  have hBridge21 : ((q11EdgeS002G030082P05U ^ 2) + (q11EdgeS002G030082Y ^ 2)) = N3.frac (57627617339509213769351837862361292615609) (24767751921301621904721737785603506250000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G030082P05LogArgument = N3.frac (57627617339509213769351837862361292615609) (24767751921301621904721737785603506250000) := rfl
  have hInt23 : (24767751921301621904721737785603506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (24767751921301621904721737785603506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (57627617339509213769351837862361292615609 : Int) * 24767751921301621904721737785603506250000 = (57627617339509213769351837862361292615609 : Int) * 24767751921301621904721737785603506250000 := rfl
  have hBridge26 : ((q11EdgeS002G030082P05U ^ 2) + (q11EdgeS002G030082Y ^ 2)) = q11EdgeS002G030082P05LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G030082P05AtanArgument_exact : q11EdgeS002G030082P05U / q11EdgeS002G030082Y = q11EdgeS002G030082P05AtanArgument := by
  have hBridge1 : q11EdgeS002G030082P05U = N3.frac (238125094620201048853) (157377736421965422500) := rfl
  have hBridge2 : q11EdgeS002G030082Y = N3.frac (12159320057500000) (62951094568786169) := rfl
  have hInt3 : (157377736421965422500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (62951094568786169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (30398300143750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (12159320057500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (238125094620201048853 : Int) * 62951094568786169 * (30398300143750000000 : Int) = (238125094620201048853 : Int) * 157377736421965422500 * (12159320057500000 : Int) := rfl
  have hBridge8 : (q11EdgeS002G030082P05U / q11EdgeS002G030082Y) = N3.frac (238125094620201048853) (30398300143750000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G030082P05AtanArgument = N3.frac (238125094620201048853) (30398300143750000000) := rfl
  have hInt10 : (30398300143750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (30398300143750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (238125094620201048853 : Int) * 30398300143750000000 = (238125094620201048853 : Int) * 30398300143750000000 := rfl
  have hBridge13 : (q11EdgeS002G030082P05U / q11EdgeS002G030082Y) = q11EdgeS002G030082P05AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G030082P05LogK : Int := 1
def q11EdgeS002G030082P05LogDown : Rat := ((39972740781 : Rat) / 34359738368)
def q11EdgeS002G030082P05LogUp : Rat := ((1279127704993 : Rat) / 1099511627776)
def q11EdgeS002G030082P05LogY : Rat := ((5613002413 : Rat) / 74332479149)
theorem q11EdgeS002G030082P05LogK_exact : logRed q11EdgeS002G030082P05LogArgument = q11EdgeS002G030082P05LogK := by
  have hBridge1 : q11EdgeS002G030082P05LogArgument = N3.frac (57627617339509213769351837862361292615609) (24767751921301621904721737785603506250000) := rfl
  have hInt2 : (24767751921301621904721737785603506250000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (8682323296238945748131975471192458221289 : Int) * 57627617339509213769351837862361292615609 + (-20201333012514676564189043653412412694006 : Int) * 24767751921301621904721737785603506250000 = 1 := rfl
  have hBridge4 : q11EdgeS002G030082P05LogArgument.num = (57627617339509213769351837862361292615609 : Int) ∧ q11EdgeS002G030082P05LogArgument.den = (24767751921301621904721737785603506250000 : Nat) := N3.canonical hInt2 (8682323296238945748131975471192458221289) (-20201333012514676564189043653412412694006) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 135 ≤ 57627617339509213769351837862361292615609 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (57627617339509213769351837862361292615609 : Nat) < 2 ^ (135 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 57627617339509213769351837862361292615609 = 135 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 134 ≤ 24767751921301621904721737785603506250000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (24767751921301621904721737785603506250000 : Nat) < 2 ^ (134 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 24767751921301621904721737785603506250000 = 134 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (24767751921301621904721737785603506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (49535503842603243809443475571207012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (57627617339509213769351837862361292615609 : Int) * 1 * (49535503842603243809443475571207012500000 : Int) = (57627617339509213769351837862361292615609 : Int) * 24767751921301621904721737785603506250000 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS002G030082P05LogArgument / pow2z (1 : Int)) = N3.frac (57627617339509213769351837862361292615609) (49535503842603243809443475571207012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (49535503842603243809443475571207012500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 49535503842603243809443475571207012499999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (57627617339509213769351837862361292615609 : Int) * 3 ≤ (4 : Int) * 49535503842603243809443475571207012500000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 25259163351885333929718388697744172153173 rfl
  have hBridge42 : (q11EdgeS002G030082P05LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (49535503842603243809443475571207012500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 49535503842603243809443475571207012499999 rfl
  have hInt45 : (2 : Int) * 49535503842603243809443475571207012500000 ≤ (57627617339509213769351837862361292615609 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 73811844333321153689168562444669852846827 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS002G030082P05LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (135 : Int) - 134 = 1 := rfl
  have he : (Nat.log2 q11EdgeS002G030082P05LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G030082P05LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 57627617339509213769351837862361292615609 : Int) - (Nat.log2 24767751921301621904721737785603506250000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS002G030082P05LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS002G030082P05LogDown_exact : rdn (q11EdgeS002G030082P05LogArgument / pow2z q11EdgeS002G030082P05LogK) = q11EdgeS002G030082P05LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G030082P05LogK = pow2z (1 : Int) := by simp only [q11EdgeS002G030082P05LogK]
  have hBridge8 : pow2z q11EdgeS002G030082P05LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G030082P05LogArgument = N3.frac (57627617339509213769351837862361292615609) (24767751921301621904721737785603506250000) := rfl
  have hInt10 : (24767751921301621904721737785603506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (49535503842603243809443475571207012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (57627617339509213769351837862361292615609 : Int) * 1 * (49535503842603243809443475571207012500000 : Int) = (57627617339509213769351837862361292615609 : Int) * 24767751921301621904721737785603506250000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS002G030082P05LogArgument / pow2z q11EdgeS002G030082P05LogK) = N3.frac (57627617339509213769351837862361292615609) (49535503842603243809443475571207012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (49535503842603243809443475571207012500000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1279127704992 : Int) * 49535503842603243809443475571207012500000 ≤ (57627617339509213769351837862361292615609 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4733619701927584356050912342043855555584 rfl
  have hInt18 : (57627617339509213769351837862361292615609 : Int) * 1099511627776 < ((1279127704992 : Int)+1) * 49535503842603243809443475571207012500000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 44801884140675659453392563229163156944415 rfl
  have hBridge19 : (rdn (q11EdgeS002G030082P05LogArgument / pow2z q11EdgeS002G030082P05LogK)) = N3.frac (1279127704992) 1099511627776 := root129_rdn_cert (1279127704992 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G030082P05LogDown = N3.frac (39972740781) (34359738368) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1279127704992 : Int) * 34359738368 = (39972740781 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS002G030082P05LogArgument / pow2z q11EdgeS002G030082P05LogK)) = q11EdgeS002G030082P05LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G030082P05LogUp_exact : rup (q11EdgeS002G030082P05LogArgument / pow2z q11EdgeS002G030082P05LogK) = q11EdgeS002G030082P05LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G030082P05LogK = pow2z (1 : Int) := by simp only [q11EdgeS002G030082P05LogK]
  have hBridge8 : pow2z q11EdgeS002G030082P05LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G030082P05LogArgument = N3.frac (57627617339509213769351837862361292615609) (24767751921301621904721737785603506250000) := rfl
  have hInt10 : (24767751921301621904721737785603506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (49535503842603243809443475571207012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (57627617339509213769351837862361292615609 : Int) * 1 * (49535503842603243809443475571207012500000 : Int) = (57627617339509213769351837862361292615609 : Int) * 24767751921301621904721737785603506250000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS002G030082P05LogArgument / pow2z q11EdgeS002G030082P05LogK) = N3.frac (57627617339509213769351837862361292615609) (49535503842603243809443475571207012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (49535503842603243809443475571207012500000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1279127704993 : Int)-1) * 49535503842603243809443475571207012500000 < (57627617339509213769351837862361292615609 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4733619701927584356050912342043855555583 rfl
  have hInt18 : (57627617339509213769351837862361292615609 : Int) * 1099511627776 ≤ (1279127704993 : Int) * 49535503842603243809443475571207012500000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 44801884140675659453392563229163156944416 rfl
  have hBridge19 : (rup (q11EdgeS002G030082P05LogArgument / pow2z q11EdgeS002G030082P05LogK)) = N3.frac (1279127704993) 1099511627776 := root129_rup_cert (1279127704993 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G030082P05LogUp = N3.frac (1279127704993) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1279127704993 : Int) * 1099511627776 = (1279127704993 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS002G030082P05LogArgument / pow2z q11EdgeS002G030082P05LogK)) = q11EdgeS002G030082P05LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G030082P05LogY_exact : logCoordinate q11EdgeS002G030082P05LogDown = q11EdgeS002G030082P05LogY := by
  have hBridge1 : q11EdgeS002G030082P05LogDown = N3.frac (39972740781) (34359738368) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((39972740781 : Int) * 1 - (1 : Int) * 34359738368) * (34359738368 : Int) = (5613002413 : Int) * 34359738368 * 1 := rfl
  have hBridge7 : (q11EdgeS002G030082P05LogDown - (1 : Rat)) = N3.frac (5613002413) (34359738368) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((39972740781 : Int) * 1 + (1 : Int) * 34359738368) * (34359738368 : Int) = (74332479149 : Int) * 34359738368 * 1 := rfl
  have hBridge13 : (q11EdgeS002G030082P05LogDown + (1 : Rat)) = N3.frac (74332479149) (34359738368) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (74332479149 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (74332479149 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (5613002413 : Int) * 34359738368 * (74332479149 : Int) = (5613002413 : Int) * 34359738368 * (74332479149 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G030082P05LogDown - (1 : Rat)) / (q11EdgeS002G030082P05LogDown + (1 : Rat))) = N3.frac (5613002413) (74332479149) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G030082P05LogDown = ((q11EdgeS002G030082P05LogDown - (1 : Rat)) / (q11EdgeS002G030082P05LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G030082P05LogDown = N3.frac (5613002413) (74332479149) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G030082P05LogY = N3.frac (5613002413) (74332479149) := rfl
  have hInt23 : (74332479149 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (74332479149 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (5613002413 : Int) * 74332479149 = (5613002413 : Int) * 74332479149 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G030082P05LogDown = q11EdgeS002G030082P05LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G030082P05LogH0 : Rat := ((17877917270178298217527996174874723806049170119667584987448820760371755221872239646026619876116910236834676783308 : Rat) / 17843885014567404791105326457263610311970413771761476077587707891506155391623938829935675629779587175050940768465)
def q11EdgeS002G030082P05LogH1 : Rat := ((1080190308966175157948989755240349845120692815991057433839980587690980061920179007664218947 : Rat) / 3229476886215978954285400179363118365450512177144843124627473319484257825825139677707415465)
def q11EdgeS002G030082P05LogH2 : Rat := ((117375658449620682805904249876846655574069902403133675331270043343968 : Rat) / 584487119822213302084354661502607839805564762931938948599804916662465)
def q11EdgeS002G030082P05LogH3 : Rat := ((3035850824635753091561000715248053537940569055 : Rat) / 21156689165120677810197952627666116972329701893)
def q11EdgeS002G030082P05LogH4 : Rat := ((61062044185596811809332 : Rat) / 547006428187215456655899)
def q11EdgeS002G030082P05LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G030082P05LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G030082P05LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G030082P05LogP1 : Rat := ((31505796088343822569 : Rat) / 5525317456436519764201)
def q11EdgeS002G030082P05LogP2 : Rat := ((992615187160300911242850834102953759761 : Rat) / 30529132994402132482248127889850096641168401)
def q11EdgeS002G030082P05LogP3 : Rat := ((31273131680865679782015715501164935510188075987137235846009 : Rat) / 168683151463842222823767579077231699799585790167947748513652212601)
def q11EdgeS002G030082P05LogP4 : Rat := ((985284909781279207004881948357707187941639419199627253395388457996925702777121 : Rat) / 932027961389892916099682591446787407056424870748872474639963439966596775129910440896801)
def q11EdgeS002G030082P05LogP5 : Rat := ((31042185456491222564568084530528770453527256202034068698263498163304710554963521126933608176643849 : Rat) / 5149750364954517977230974446540724476759138173668535664527477024965701411724080470399906386660775519495221001)
def q11EdgeS002G030082P05LogP6 : Rat := ((978008765128764658032131734879687219924884575037161735575377909352000176731976220016459197462578679049195805961228081 : Rat) / 28454005587773536640664073534871884218641145987225327765413995773094430922506377849007662482795184824442048566948940605902903185201)
theorem q11EdgeS002G030082P05LogH6_exact : hsum (q11EdgeS002G030082P05LogY ^ 2) 6 0 = q11EdgeS002G030082P05LogH6 := by
  have hBridge1 : q11EdgeS002G030082P05LogY = N3.frac (5613002413) (74332479149) := rfl
  have hInt2 : (74332479149 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (74332479149 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5525317456436519764201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5613002413 : Int) * (5613002413 : Int) * (5525317456436519764201 : Int) = (31505796088343822569 : Int) * 74332479149 * 74332479149 := rfl
  have hBridge6 : (q11EdgeS002G030082P05LogY * q11EdgeS002G030082P05LogY) = N3.frac (31505796088343822569) (5525317456436519764201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G030082P05LogY ^ 2) = (q11EdgeS002G030082P05LogY * q11EdgeS002G030082P05LogY) := pow_two q11EdgeS002G030082P05LogY
  have hBridge8 : (q11EdgeS002G030082P05LogY ^ 2) = N3.frac (31505796088343822569) (5525317456436519764201) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G030082P05LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G030082P05LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G030082P05LogH5_exact : hsum (q11EdgeS002G030082P05LogY ^ 2) 5 1 = q11EdgeS002G030082P05LogH5 := by
  have hBridge1 : q11EdgeS002G030082P05LogY = N3.frac (5613002413) (74332479149) := rfl
  have hInt2 : (74332479149 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (74332479149 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5525317456436519764201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5613002413 : Int) * (5613002413 : Int) * (5525317456436519764201 : Int) = (31505796088343822569 : Int) * 74332479149 * 74332479149 := rfl
  have hBridge6 : (q11EdgeS002G030082P05LogY * q11EdgeS002G030082P05LogY) = N3.frac (31505796088343822569) (5525317456436519764201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G030082P05LogY ^ 2) = (q11EdgeS002G030082P05LogY * q11EdgeS002G030082P05LogY) := pow_two q11EdgeS002G030082P05LogY
  have hBridge8 : (q11EdgeS002G030082P05LogY ^ 2) = N3.frac (31505796088343822569) (5525317456436519764201) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G030082P05LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G030082P05LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (5525317456436519764201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (31505796088343822569 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 5525317456436519764201 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G030082P05LogY ^ 2) * q11EdgeS002G030082P05LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G030082P05LogY ^ 2) * q11EdgeS002G030082P05LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G030082P05LogY ^ 2) * q11EdgeS002G030082P05LogH6)) = q11EdgeS002G030082P05LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G030082P05LogY ^ 2) 5 0 q11EdgeS002G030082P05LogH6 q11EdgeS002G030082P05LogH5 q11EdgeS002G030082P05LogH6_exact hBridge32
theorem q11EdgeS002G030082P05LogH4_exact : hsum (q11EdgeS002G030082P05LogY ^ 2) 4 2 = q11EdgeS002G030082P05LogH4 := by
  have hBridge1 : q11EdgeS002G030082P05LogY = N3.frac (5613002413) (74332479149) := rfl
  have hInt2 : (74332479149 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (74332479149 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5525317456436519764201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5613002413 : Int) * (5613002413 : Int) * (5525317456436519764201 : Int) = (31505796088343822569 : Int) * 74332479149 * 74332479149 := rfl
  have hBridge6 : (q11EdgeS002G030082P05LogY * q11EdgeS002G030082P05LogY) = N3.frac (31505796088343822569) (5525317456436519764201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G030082P05LogY ^ 2) = (q11EdgeS002G030082P05LogY * q11EdgeS002G030082P05LogY) := pow_two q11EdgeS002G030082P05LogY
  have hBridge8 : (q11EdgeS002G030082P05LogY ^ 2) = N3.frac (31505796088343822569) (5525317456436519764201) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G030082P05LogH4 = N3.frac (61062044185596811809332) (547006428187215456655899) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G030082P05LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (5525317456436519764201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (60778492020801717406211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (31505796088343822569 : Int) * (1 : Int) * (60778492020801717406211 : Int) = (31505796088343822569 : Int) * 5525317456436519764201 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G030082P05LogY ^ 2) * q11EdgeS002G030082P05LogH5) = N3.frac (31505796088343822569) (60778492020801717406211) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (60778492020801717406211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (547006428187215456655899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 60778492020801717406211 + (31505796088343822569 : Int) * 9) * (547006428187215456655899 : Int) = (61062044185596811809332 : Int) * 9 * 60778492020801717406211 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G030082P05LogY ^ 2) * q11EdgeS002G030082P05LogH5)) = N3.frac (61062044185596811809332) (547006428187215456655899) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (547006428187215456655899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (547006428187215456655899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (61062044185596811809332 : Int) * 547006428187215456655899 = (61062044185596811809332 : Int) * 547006428187215456655899 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G030082P05LogY ^ 2) * q11EdgeS002G030082P05LogH5)) = q11EdgeS002G030082P05LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G030082P05LogY ^ 2) 4 1 q11EdgeS002G030082P05LogH5 q11EdgeS002G030082P05LogH4 q11EdgeS002G030082P05LogH5_exact hBridge32
theorem q11EdgeS002G030082P05LogH3_exact : hsum (q11EdgeS002G030082P05LogY ^ 2) 3 3 = q11EdgeS002G030082P05LogH3 := by
  have hBridge1 : q11EdgeS002G030082P05LogY = N3.frac (5613002413) (74332479149) := rfl
  have hInt2 : (74332479149 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (74332479149 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5525317456436519764201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5613002413 : Int) * (5613002413 : Int) * (5525317456436519764201 : Int) = (31505796088343822569 : Int) * 74332479149 * 74332479149 := rfl
  have hBridge6 : (q11EdgeS002G030082P05LogY * q11EdgeS002G030082P05LogY) = N3.frac (31505796088343822569) (5525317456436519764201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G030082P05LogY ^ 2) = (q11EdgeS002G030082P05LogY * q11EdgeS002G030082P05LogY) := pow_two q11EdgeS002G030082P05LogY
  have hBridge8 : (q11EdgeS002G030082P05LogY ^ 2) = N3.frac (31505796088343822569) (5525317456436519764201) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G030082P05LogH3 = N3.frac (3035850824635753091561000715248053537940569055) (21156689165120677810197952627666116972329701893) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G030082P05LogH4 = N3.frac (61062044185596811809332) (547006428187215456655899) := rfl
  have hInt19 : (5525317456436519764201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (547006428187215456655899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3022384166445811115742564661095159567475671699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (31505796088343822569 : Int) * (61062044185596811809332 : Int) * (3022384166445811115742564661095159567475671699 : Int) = (1923808312848853688348007736127710066413908 : Int) * 5525317456436519764201 * 547006428187215456655899 := rfl
  have hBridge23 : ((q11EdgeS002G030082P05LogY ^ 2) * q11EdgeS002G030082P05LogH4) = N3.frac (1923808312848853688348007736127710066413908) (3022384166445811115742564661095159567475671699) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3022384166445811115742564661095159567475671699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (21156689165120677810197952627666116972329701893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3022384166445811115742564661095159567475671699 + (1923808312848853688348007736127710066413908 : Int) * 7) * (21156689165120677810197952627666116972329701893 : Int) = (3035850824635753091561000715248053537940569055 : Int) * 7 * 3022384166445811115742564661095159567475671699 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G030082P05LogY ^ 2) * q11EdgeS002G030082P05LogH4)) = N3.frac (3035850824635753091561000715248053537940569055) (21156689165120677810197952627666116972329701893) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (21156689165120677810197952627666116972329701893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (21156689165120677810197952627666116972329701893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3035850824635753091561000715248053537940569055 : Int) * 21156689165120677810197952627666116972329701893 = (3035850824635753091561000715248053537940569055 : Int) * 21156689165120677810197952627666116972329701893 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G030082P05LogY ^ 2) * q11EdgeS002G030082P05LogH4)) = q11EdgeS002G030082P05LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G030082P05LogY ^ 2) 3 2 q11EdgeS002G030082P05LogH4 q11EdgeS002G030082P05LogH3 q11EdgeS002G030082P05LogH4_exact hBridge32
theorem q11EdgeS002G030082P05LogH2_exact : hsum (q11EdgeS002G030082P05LogY ^ 2) 2 4 = q11EdgeS002G030082P05LogH2 := by
  have hBridge1 : q11EdgeS002G030082P05LogY = N3.frac (5613002413) (74332479149) := rfl
  have hInt2 : (74332479149 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (74332479149 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5525317456436519764201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5613002413 : Int) * (5613002413 : Int) * (5525317456436519764201 : Int) = (31505796088343822569 : Int) * 74332479149 * 74332479149 := rfl
  have hBridge6 : (q11EdgeS002G030082P05LogY * q11EdgeS002G030082P05LogY) = N3.frac (31505796088343822569) (5525317456436519764201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G030082P05LogY ^ 2) = (q11EdgeS002G030082P05LogY * q11EdgeS002G030082P05LogY) := pow_two q11EdgeS002G030082P05LogY
  have hBridge8 : (q11EdgeS002G030082P05LogY ^ 2) = N3.frac (31505796088343822569) (5525317456436519764201) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G030082P05LogH2 = N3.frac (117375658449620682805904249876846655574069902403133675331270043343968) (584487119822213302084354661502607839805564762931938948599804916662465) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G030082P05LogH3 = N3.frac (3035850824635753091561000715248053537940569055) (21156689165120677810197952627666116972329701893) := rfl
  have hInt19 : (5525317456436519764201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (21156689165120677810197952627666116972329701893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (116897423964442660416870932300521567961112952586387789719960983332493 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (31505796088343822569 : Int) * (3035850824635753091561000715248053537940569055 : Int) * (116897423964442660416870932300521567961112952586387789719960983332493 : Int) = (95646897035604477806663515265017522591389963349177122261812002295 : Int) * 5525317456436519764201 * 21156689165120677810197952627666116972329701893 := rfl
  have hBridge23 : ((q11EdgeS002G030082P05LogY ^ 2) * q11EdgeS002G030082P05LogH3) = N3.frac (95646897035604477806663515265017522591389963349177122261812002295) (116897423964442660416870932300521567961112952586387789719960983332493) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (116897423964442660416870932300521567961112952586387789719960983332493 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (584487119822213302084354661502607839805564762931938948599804916662465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 116897423964442660416870932300521567961112952586387789719960983332493 + (95646897035604477806663515265017522591389963349177122261812002295 : Int) * 5) * (584487119822213302084354661502607839805564762931938948599804916662465 : Int) = (117375658449620682805904249876846655574069902403133675331270043343968 : Int) * 5 * 116897423964442660416870932300521567961112952586387789719960983332493 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G030082P05LogY ^ 2) * q11EdgeS002G030082P05LogH3)) = N3.frac (117375658449620682805904249876846655574069902403133675331270043343968) (584487119822213302084354661502607839805564762931938948599804916662465) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (584487119822213302084354661502607839805564762931938948599804916662465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (584487119822213302084354661502607839805564762931938948599804916662465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (117375658449620682805904249876846655574069902403133675331270043343968 : Int) * 584487119822213302084354661502607839805564762931938948599804916662465 = (117375658449620682805904249876846655574069902403133675331270043343968 : Int) * 584487119822213302084354661502607839805564762931938948599804916662465 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G030082P05LogY ^ 2) * q11EdgeS002G030082P05LogH3)) = q11EdgeS002G030082P05LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G030082P05LogY ^ 2) 2 3 q11EdgeS002G030082P05LogH3 q11EdgeS002G030082P05LogH2 q11EdgeS002G030082P05LogH3_exact hBridge32
theorem q11EdgeS002G030082P05LogH1_exact : hsum (q11EdgeS002G030082P05LogY ^ 2) 1 5 = q11EdgeS002G030082P05LogH1 := by
  have hBridge1 : q11EdgeS002G030082P05LogY = N3.frac (5613002413) (74332479149) := rfl
  have hInt2 : (74332479149 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (74332479149 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5525317456436519764201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5613002413 : Int) * (5613002413 : Int) * (5525317456436519764201 : Int) = (31505796088343822569 : Int) * 74332479149 * 74332479149 := rfl
  have hBridge6 : (q11EdgeS002G030082P05LogY * q11EdgeS002G030082P05LogY) = N3.frac (31505796088343822569) (5525317456436519764201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G030082P05LogY ^ 2) = (q11EdgeS002G030082P05LogY * q11EdgeS002G030082P05LogY) := pow_two q11EdgeS002G030082P05LogY
  have hBridge8 : (q11EdgeS002G030082P05LogY ^ 2) = N3.frac (31505796088343822569) (5525317456436519764201) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G030082P05LogH1 = N3.frac (1080190308966175157948989755240349845120692815991057433839980587690980061920179007664218947) (3229476886215978954285400179363118365450512177144843124627473319484257825825139677707415465) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G030082P05LogH2 = N3.frac (117375658449620682805904249876846655574069902403133675331270043343968) (584487119822213302084354661502607839805564762931938948599804916662465) := rfl
  have hInt19 : (5525317456436519764201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (584487119822213302084354661502607839805564762931938948599804916662465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3229476886215978954285400179363118365450512177144843124627473319484257825825139677707415465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (31505796088343822569 : Int) * (117375658449620682805904249876846655574069902403133675331270043343968 : Int) * (3229476886215978954285400179363118365450512177144843124627473319484257825825139677707415465 : Int) = (3698013560848839853856362119310389970522090276109725630822814529560786645132448428413792 : Int) * 5525317456436519764201 * 584487119822213302084354661502607839805564762931938948599804916662465 := rfl
  have hBridge23 : ((q11EdgeS002G030082P05LogY ^ 2) * q11EdgeS002G030082P05LogH2) = N3.frac (3698013560848839853856362119310389970522090276109725630822814529560786645132448428413792) (3229476886215978954285400179363118365450512177144843124627473319484257825825139677707415465) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3229476886215978954285400179363118365450512177144843124627473319484257825825139677707415465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (3229476886215978954285400179363118365450512177144843124627473319484257825825139677707415465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3229476886215978954285400179363118365450512177144843124627473319484257825825139677707415465 + (3698013560848839853856362119310389970522090276109725630822814529560786645132448428413792 : Int) * 3) * (3229476886215978954285400179363118365450512177144843124627473319484257825825139677707415465 : Int) = (1080190308966175157948989755240349845120692815991057433839980587690980061920179007664218947 : Int) * 3 * 3229476886215978954285400179363118365450512177144843124627473319484257825825139677707415465 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G030082P05LogY ^ 2) * q11EdgeS002G030082P05LogH2)) = N3.frac (1080190308966175157948989755240349845120692815991057433839980587690980061920179007664218947) (3229476886215978954285400179363118365450512177144843124627473319484257825825139677707415465) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (3229476886215978954285400179363118365450512177144843124627473319484257825825139677707415465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3229476886215978954285400179363118365450512177144843124627473319484257825825139677707415465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1080190308966175157948989755240349845120692815991057433839980587690980061920179007664218947 : Int) * 3229476886215978954285400179363118365450512177144843124627473319484257825825139677707415465 = (1080190308966175157948989755240349845120692815991057433839980587690980061920179007664218947 : Int) * 3229476886215978954285400179363118365450512177144843124627473319484257825825139677707415465 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G030082P05LogY ^ 2) * q11EdgeS002G030082P05LogH2)) = q11EdgeS002G030082P05LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G030082P05LogY ^ 2) 1 4 q11EdgeS002G030082P05LogH2 q11EdgeS002G030082P05LogH1 q11EdgeS002G030082P05LogH2_exact hBridge32
theorem q11EdgeS002G030082P05LogH0_exact : hsum (q11EdgeS002G030082P05LogY ^ 2) 0 6 = q11EdgeS002G030082P05LogH0 := by
  have hBridge1 : q11EdgeS002G030082P05LogY = N3.frac (5613002413) (74332479149) := rfl
  have hInt2 : (74332479149 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (74332479149 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5525317456436519764201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5613002413 : Int) * (5613002413 : Int) * (5525317456436519764201 : Int) = (31505796088343822569 : Int) * 74332479149 * 74332479149 := rfl
  have hBridge6 : (q11EdgeS002G030082P05LogY * q11EdgeS002G030082P05LogY) = N3.frac (31505796088343822569) (5525317456436519764201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G030082P05LogY ^ 2) = (q11EdgeS002G030082P05LogY * q11EdgeS002G030082P05LogY) := pow_two q11EdgeS002G030082P05LogY
  have hBridge8 : (q11EdgeS002G030082P05LogY ^ 2) = N3.frac (31505796088343822569) (5525317456436519764201) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G030082P05LogH0 = N3.frac (17877917270178298217527996174874723806049170119667584987448820760371755221872239646026619876116910236834676783308) (17843885014567404791105326457263610311970413771761476077587707891506155391623938829935675629779587175050940768465) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G030082P05LogH1 = N3.frac (1080190308966175157948989755240349845120692815991057433839980587690980061920179007664218947) (3229476886215978954285400179363118365450512177144843124627473319484257825825139677707415465) := rfl
  have hInt19 : (5525317456436519764201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3229476886215978954285400179363118365450512177144843124627473319484257825825139677707415465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (17843885014567404791105326457263610311970413771761476077587707891506155391623938829935675629779587175050940768465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (31505796088343822569 : Int) * (1080190308966175157948989755240349845120692815991057433839980587690980061920179007664218947 : Int) * (17843885014567404791105326457263610311970413771761476077587707891506155391623938829935675629779587175050940768465 : Int) = (34032255610893426422669717611113494078756347906108909861112868865599830248300816090944246337323061783736014843 : Int) * 5525317456436519764201 * 3229476886215978954285400179363118365450512177144843124627473319484257825825139677707415465 := rfl
  have hBridge23 : ((q11EdgeS002G030082P05LogY ^ 2) * q11EdgeS002G030082P05LogH1) = N3.frac (34032255610893426422669717611113494078756347906108909861112868865599830248300816090944246337323061783736014843) (17843885014567404791105326457263610311970413771761476077587707891506155391623938829935675629779587175050940768465) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (17843885014567404791105326457263610311970413771761476077587707891506155391623938829935675629779587175050940768465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (17843885014567404791105326457263610311970413771761476077587707891506155391623938829935675629779587175050940768465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 17843885014567404791105326457263610311970413771761476077587707891506155391623938829935675629779587175050940768465 + (34032255610893426422669717611113494078756347906108909861112868865599830248300816090944246337323061783736014843 : Int) * 1) * (17843885014567404791105326457263610311970413771761476077587707891506155391623938829935675629779587175050940768465 : Int) = (17877917270178298217527996174874723806049170119667584987448820760371755221872239646026619876116910236834676783308 : Int) * 1 * 17843885014567404791105326457263610311970413771761476077587707891506155391623938829935675629779587175050940768465 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G030082P05LogY ^ 2) * q11EdgeS002G030082P05LogH1)) = N3.frac (17877917270178298217527996174874723806049170119667584987448820760371755221872239646026619876116910236834676783308) (17843885014567404791105326457263610311970413771761476077587707891506155391623938829935675629779587175050940768465) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (17843885014567404791105326457263610311970413771761476077587707891506155391623938829935675629779587175050940768465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (17843885014567404791105326457263610311970413771761476077587707891506155391623938829935675629779587175050940768465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (17877917270178298217527996174874723806049170119667584987448820760371755221872239646026619876116910236834676783308 : Int) * 17843885014567404791105326457263610311970413771761476077587707891506155391623938829935675629779587175050940768465 = (17877917270178298217527996174874723806049170119667584987448820760371755221872239646026619876116910236834676783308 : Int) * 17843885014567404791105326457263610311970413771761476077587707891506155391623938829935675629779587175050940768465 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G030082P05LogY ^ 2) * q11EdgeS002G030082P05LogH1)) = q11EdgeS002G030082P05LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G030082P05LogY ^ 2) 0 5 q11EdgeS002G030082P05LogH1 q11EdgeS002G030082P05LogH0 q11EdgeS002G030082P05LogH1_exact hBridge32
theorem q11EdgeS002G030082P05LogP0_exact : (q11EdgeS002G030082P05LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G030082P05LogP0 := by
  have hBridge1 : q11EdgeS002G030082P05LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G030082P05LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G030082P05LogP1_exact : (q11EdgeS002G030082P05LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G030082P05LogP1 := by
  have hBridge1 : q11EdgeS002G030082P05LogP1 = N3.frac (31505796088343822569) (5525317456436519764201) := rfl
  have hBridge2 : q11EdgeS002G030082P05LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G030082P05LogY = N3.frac (5613002413) (74332479149) := rfl
  have hInt4 : (74332479149 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (74332479149 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5525317456436519764201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (5613002413 : Int) * (5613002413 : Int) * (5525317456436519764201 : Int) = (31505796088343822569 : Int) * 74332479149 * 74332479149 := rfl
  have hBridge8 : (q11EdgeS002G030082P05LogY * q11EdgeS002G030082P05LogY) = N3.frac (31505796088343822569) (5525317456436519764201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G030082P05LogY ^ 2) = (q11EdgeS002G030082P05LogY * q11EdgeS002G030082P05LogY) := pow_two q11EdgeS002G030082P05LogY
  have hBridge10 : (q11EdgeS002G030082P05LogY ^ 2) = N3.frac (31505796088343822569) (5525317456436519764201) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5525317456436519764201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5525317456436519764201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (31505796088343822569 : Int) * (5525317456436519764201 : Int) = (31505796088343822569 : Int) * 1 * 5525317456436519764201 := rfl
  have hBridge15 : (q11EdgeS002G030082P05LogP0 * (q11EdgeS002G030082P05LogY ^ 2)) = N3.frac (31505796088343822569) (5525317456436519764201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5525317456436519764201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5525317456436519764201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (31505796088343822569 : Int) * 5525317456436519764201 = (31505796088343822569 : Int) * 5525317456436519764201 := rfl
  have hBridge19 : (q11EdgeS002G030082P05LogP0 * (q11EdgeS002G030082P05LogY ^ 2)) = q11EdgeS002G030082P05LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G030082P05LogY ^ 2) 0 q11EdgeS002G030082P05LogP0 q11EdgeS002G030082P05LogP1 q11EdgeS002G030082P05LogP0_exact hBridge19
theorem q11EdgeS002G030082P05LogP2_exact : (q11EdgeS002G030082P05LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G030082P05LogP2 := by
  have hBridge1 : q11EdgeS002G030082P05LogP2 = N3.frac (992615187160300911242850834102953759761) (30529132994402132482248127889850096641168401) := rfl
  have hBridge2 : q11EdgeS002G030082P05LogP1 = N3.frac (31505796088343822569) (5525317456436519764201) := rfl
  have hBridge3 : q11EdgeS002G030082P05LogY = N3.frac (5613002413) (74332479149) := rfl
  have hInt4 : (74332479149 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (74332479149 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5525317456436519764201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (5613002413 : Int) * (5613002413 : Int) * (5525317456436519764201 : Int) = (31505796088343822569 : Int) * 74332479149 * 74332479149 := rfl
  have hBridge8 : (q11EdgeS002G030082P05LogY * q11EdgeS002G030082P05LogY) = N3.frac (31505796088343822569) (5525317456436519764201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G030082P05LogY ^ 2) = (q11EdgeS002G030082P05LogY * q11EdgeS002G030082P05LogY) := pow_two q11EdgeS002G030082P05LogY
  have hBridge10 : (q11EdgeS002G030082P05LogY ^ 2) = N3.frac (31505796088343822569) (5525317456436519764201) := hBridge9.trans hBridge8
  have hInt11 : (5525317456436519764201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5525317456436519764201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (30529132994402132482248127889850096641168401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (31505796088343822569 : Int) * (31505796088343822569 : Int) * (30529132994402132482248127889850096641168401 : Int) = (992615187160300911242850834102953759761 : Int) * 5525317456436519764201 * 5525317456436519764201 := rfl
  have hBridge15 : (q11EdgeS002G030082P05LogP1 * (q11EdgeS002G030082P05LogY ^ 2)) = N3.frac (992615187160300911242850834102953759761) (30529132994402132482248127889850096641168401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (30529132994402132482248127889850096641168401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (30529132994402132482248127889850096641168401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (992615187160300911242850834102953759761 : Int) * 30529132994402132482248127889850096641168401 = (992615187160300911242850834102953759761 : Int) * 30529132994402132482248127889850096641168401 := rfl
  have hBridge19 : (q11EdgeS002G030082P05LogP1 * (q11EdgeS002G030082P05LogY ^ 2)) = q11EdgeS002G030082P05LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G030082P05LogY ^ 2) 1 q11EdgeS002G030082P05LogP1 q11EdgeS002G030082P05LogP2 q11EdgeS002G030082P05LogP1_exact hBridge19
theorem q11EdgeS002G030082P05LogP3_exact : (q11EdgeS002G030082P05LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G030082P05LogP3 := by
  have hBridge1 : q11EdgeS002G030082P05LogP3 = N3.frac (31273131680865679782015715501164935510188075987137235846009) (168683151463842222823767579077231699799585790167947748513652212601) := rfl
  have hBridge2 : q11EdgeS002G030082P05LogP2 = N3.frac (992615187160300911242850834102953759761) (30529132994402132482248127889850096641168401) := rfl
  have hBridge3 : q11EdgeS002G030082P05LogY = N3.frac (5613002413) (74332479149) := rfl
  have hInt4 : (74332479149 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (74332479149 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5525317456436519764201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (5613002413 : Int) * (5613002413 : Int) * (5525317456436519764201 : Int) = (31505796088343822569 : Int) * 74332479149 * 74332479149 := rfl
  have hBridge8 : (q11EdgeS002G030082P05LogY * q11EdgeS002G030082P05LogY) = N3.frac (31505796088343822569) (5525317456436519764201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G030082P05LogY ^ 2) = (q11EdgeS002G030082P05LogY * q11EdgeS002G030082P05LogY) := pow_two q11EdgeS002G030082P05LogY
  have hBridge10 : (q11EdgeS002G030082P05LogY ^ 2) = N3.frac (31505796088343822569) (5525317456436519764201) := hBridge9.trans hBridge8
  have hInt11 : (30529132994402132482248127889850096641168401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5525317456436519764201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (168683151463842222823767579077231699799585790167947748513652212601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (992615187160300911242850834102953759761 : Int) * (31505796088343822569 : Int) * (168683151463842222823767579077231699799585790167947748513652212601 : Int) = (31273131680865679782015715501164935510188075987137235846009 : Int) * 30529132994402132482248127889850096641168401 * 5525317456436519764201 := rfl
  have hBridge15 : (q11EdgeS002G030082P05LogP2 * (q11EdgeS002G030082P05LogY ^ 2)) = N3.frac (31273131680865679782015715501164935510188075987137235846009) (168683151463842222823767579077231699799585790167947748513652212601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (168683151463842222823767579077231699799585790167947748513652212601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (168683151463842222823767579077231699799585790167947748513652212601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (31273131680865679782015715501164935510188075987137235846009 : Int) * 168683151463842222823767579077231699799585790167947748513652212601 = (31273131680865679782015715501164935510188075987137235846009 : Int) * 168683151463842222823767579077231699799585790167947748513652212601 := rfl
  have hBridge19 : (q11EdgeS002G030082P05LogP2 * (q11EdgeS002G030082P05LogY ^ 2)) = q11EdgeS002G030082P05LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G030082P05LogY ^ 2) 2 q11EdgeS002G030082P05LogP2 q11EdgeS002G030082P05LogP3 q11EdgeS002G030082P05LogP2_exact hBridge19
theorem q11EdgeS002G030082P05LogP4_exact : (q11EdgeS002G030082P05LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G030082P05LogP4 := by
  have hBridge1 : q11EdgeS002G030082P05LogP4 = N3.frac (985284909781279207004881948357707187941639419199627253395388457996925702777121) (932027961389892916099682591446787407056424870748872474639963439966596775129910440896801) := rfl
  have hBridge2 : q11EdgeS002G030082P05LogP3 = N3.frac (31273131680865679782015715501164935510188075987137235846009) (168683151463842222823767579077231699799585790167947748513652212601) := rfl
  have hBridge3 : q11EdgeS002G030082P05LogY = N3.frac (5613002413) (74332479149) := rfl
  have hInt4 : (74332479149 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (74332479149 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5525317456436519764201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (5613002413 : Int) * (5613002413 : Int) * (5525317456436519764201 : Int) = (31505796088343822569 : Int) * 74332479149 * 74332479149 := rfl
  have hBridge8 : (q11EdgeS002G030082P05LogY * q11EdgeS002G030082P05LogY) = N3.frac (31505796088343822569) (5525317456436519764201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G030082P05LogY ^ 2) = (q11EdgeS002G030082P05LogY * q11EdgeS002G030082P05LogY) := pow_two q11EdgeS002G030082P05LogY
  have hBridge10 : (q11EdgeS002G030082P05LogY ^ 2) = N3.frac (31505796088343822569) (5525317456436519764201) := hBridge9.trans hBridge8
  have hInt11 : (168683151463842222823767579077231699799585790167947748513652212601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5525317456436519764201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (932027961389892916099682591446787407056424870748872474639963439966596775129910440896801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (31273131680865679782015715501164935510188075987137235846009 : Int) * (31505796088343822569 : Int) * (932027961389892916099682591446787407056424870748872474639963439966596775129910440896801 : Int) = (985284909781279207004881948357707187941639419199627253395388457996925702777121 : Int) * 168683151463842222823767579077231699799585790167947748513652212601 * 5525317456436519764201 := rfl
  have hBridge15 : (q11EdgeS002G030082P05LogP3 * (q11EdgeS002G030082P05LogY ^ 2)) = N3.frac (985284909781279207004881948357707187941639419199627253395388457996925702777121) (932027961389892916099682591446787407056424870748872474639963439966596775129910440896801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (932027961389892916099682591446787407056424870748872474639963439966596775129910440896801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (932027961389892916099682591446787407056424870748872474639963439966596775129910440896801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (985284909781279207004881948357707187941639419199627253395388457996925702777121 : Int) * 932027961389892916099682591446787407056424870748872474639963439966596775129910440896801 = (985284909781279207004881948357707187941639419199627253395388457996925702777121 : Int) * 932027961389892916099682591446787407056424870748872474639963439966596775129910440896801 := rfl
  have hBridge19 : (q11EdgeS002G030082P05LogP3 * (q11EdgeS002G030082P05LogY ^ 2)) = q11EdgeS002G030082P05LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G030082P05LogY ^ 2) 3 q11EdgeS002G030082P05LogP3 q11EdgeS002G030082P05LogP4 q11EdgeS002G030082P05LogP3_exact hBridge19
theorem q11EdgeS002G030082P05LogP5_exact : (q11EdgeS002G030082P05LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G030082P05LogP5 := by
  have hBridge1 : q11EdgeS002G030082P05LogP5 = N3.frac (31042185456491222564568084530528770453527256202034068698263498163304710554963521126933608176643849) (5149750364954517977230974446540724476759138173668535664527477024965701411724080470399906386660775519495221001) := rfl
  have hBridge2 : q11EdgeS002G030082P05LogP4 = N3.frac (985284909781279207004881948357707187941639419199627253395388457996925702777121) (932027961389892916099682591446787407056424870748872474639963439966596775129910440896801) := rfl
  have hBridge3 : q11EdgeS002G030082P05LogY = N3.frac (5613002413) (74332479149) := rfl
  have hInt4 : (74332479149 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (74332479149 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5525317456436519764201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (5613002413 : Int) * (5613002413 : Int) * (5525317456436519764201 : Int) = (31505796088343822569 : Int) * 74332479149 * 74332479149 := rfl
  have hBridge8 : (q11EdgeS002G030082P05LogY * q11EdgeS002G030082P05LogY) = N3.frac (31505796088343822569) (5525317456436519764201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G030082P05LogY ^ 2) = (q11EdgeS002G030082P05LogY * q11EdgeS002G030082P05LogY) := pow_two q11EdgeS002G030082P05LogY
  have hBridge10 : (q11EdgeS002G030082P05LogY ^ 2) = N3.frac (31505796088343822569) (5525317456436519764201) := hBridge9.trans hBridge8
  have hInt11 : (932027961389892916099682591446787407056424870748872474639963439966596775129910440896801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5525317456436519764201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5149750364954517977230974446540724476759138173668535664527477024965701411724080470399906386660775519495221001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (985284909781279207004881948357707187941639419199627253395388457996925702777121 : Int) * (31505796088343822569 : Int) * (5149750364954517977230974446540724476759138173668535664527477024965701411724080470399906386660775519495221001 : Int) = (31042185456491222564568084530528770453527256202034068698263498163304710554963521126933608176643849 : Int) * 932027961389892916099682591446787407056424870748872474639963439966596775129910440896801 * 5525317456436519764201 := rfl
  have hBridge15 : (q11EdgeS002G030082P05LogP4 * (q11EdgeS002G030082P05LogY ^ 2)) = N3.frac (31042185456491222564568084530528770453527256202034068698263498163304710554963521126933608176643849) (5149750364954517977230974446540724476759138173668535664527477024965701411724080470399906386660775519495221001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5149750364954517977230974446540724476759138173668535664527477024965701411724080470399906386660775519495221001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5149750364954517977230974446540724476759138173668535664527477024965701411724080470399906386660775519495221001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (31042185456491222564568084530528770453527256202034068698263498163304710554963521126933608176643849 : Int) * 5149750364954517977230974446540724476759138173668535664527477024965701411724080470399906386660775519495221001 = (31042185456491222564568084530528770453527256202034068698263498163304710554963521126933608176643849 : Int) * 5149750364954517977230974446540724476759138173668535664527477024965701411724080470399906386660775519495221001 := rfl
  have hBridge19 : (q11EdgeS002G030082P05LogP4 * (q11EdgeS002G030082P05LogY ^ 2)) = q11EdgeS002G030082P05LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G030082P05LogY ^ 2) 4 q11EdgeS002G030082P05LogP4 q11EdgeS002G030082P05LogP5 q11EdgeS002G030082P05LogP4_exact hBridge19
theorem q11EdgeS002G030082P05LogP6_exact : (q11EdgeS002G030082P05LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G030082P05LogP6 := by
  have hBridge1 : q11EdgeS002G030082P05LogP6 = N3.frac (978008765128764658032131734879687219924884575037161735575377909352000176731976220016459197462578679049195805961228081) (28454005587773536640664073534871884218641145987225327765413995773094430922506377849007662482795184824442048566948940605902903185201) := rfl
  have hBridge2 : q11EdgeS002G030082P05LogP5 = N3.frac (31042185456491222564568084530528770453527256202034068698263498163304710554963521126933608176643849) (5149750364954517977230974446540724476759138173668535664527477024965701411724080470399906386660775519495221001) := rfl
  have hBridge3 : q11EdgeS002G030082P05LogY = N3.frac (5613002413) (74332479149) := rfl
  have hInt4 : (74332479149 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (74332479149 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5525317456436519764201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (5613002413 : Int) * (5613002413 : Int) * (5525317456436519764201 : Int) = (31505796088343822569 : Int) * 74332479149 * 74332479149 := rfl
  have hBridge8 : (q11EdgeS002G030082P05LogY * q11EdgeS002G030082P05LogY) = N3.frac (31505796088343822569) (5525317456436519764201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G030082P05LogY ^ 2) = (q11EdgeS002G030082P05LogY * q11EdgeS002G030082P05LogY) := pow_two q11EdgeS002G030082P05LogY
  have hBridge10 : (q11EdgeS002G030082P05LogY ^ 2) = N3.frac (31505796088343822569) (5525317456436519764201) := hBridge9.trans hBridge8
  have hInt11 : (5149750364954517977230974446540724476759138173668535664527477024965701411724080470399906386660775519495221001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5525317456436519764201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (28454005587773536640664073534871884218641145987225327765413995773094430922506377849007662482795184824442048566948940605902903185201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (31042185456491222564568084530528770453527256202034068698263498163304710554963521126933608176643849 : Int) * (31505796088343822569 : Int) * (28454005587773536640664073534871884218641145987225327765413995773094430922506377849007662482795184824442048566948940605902903185201 : Int) = (978008765128764658032131734879687219924884575037161735575377909352000176731976220016459197462578679049195805961228081 : Int) * 5149750364954517977230974446540724476759138173668535664527477024965701411724080470399906386660775519495221001 * 5525317456436519764201 := rfl
  have hBridge15 : (q11EdgeS002G030082P05LogP5 * (q11EdgeS002G030082P05LogY ^ 2)) = N3.frac (978008765128764658032131734879687219924884575037161735575377909352000176731976220016459197462578679049195805961228081) (28454005587773536640664073534871884218641145987225327765413995773094430922506377849007662482795184824442048566948940605902903185201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (28454005587773536640664073534871884218641145987225327765413995773094430922506377849007662482795184824442048566948940605902903185201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (28454005587773536640664073534871884218641145987225327765413995773094430922506377849007662482795184824442048566948940605902903185201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (978008765128764658032131734879687219924884575037161735575377909352000176731976220016459197462578679049195805961228081 : Int) * 28454005587773536640664073534871884218641145987225327765413995773094430922506377849007662482795184824442048566948940605902903185201 = (978008765128764658032131734879687219924884575037161735575377909352000176731976220016459197462578679049195805961228081 : Int) * 28454005587773536640664073534871884218641145987225327765413995773094430922506377849007662482795184824442048566948940605902903185201 := rfl
  have hBridge19 : (q11EdgeS002G030082P05LogP5 * (q11EdgeS002G030082P05LogY ^ 2)) = q11EdgeS002G030082P05LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G030082P05LogY ^ 2) 5 q11EdgeS002G030082P05LogP5 q11EdgeS002G030082P05LogP6 q11EdgeS002G030082P05LogP5_exact hBridge19
def q11EdgeS002G030082P05LogPositive : QI := ⟨((464246486311 : Rat) / 549755813888), ((58030810789 : Rat) / 68719476736)⟩
theorem q11EdgeS002G030082P05LogPositive_exact : logPos q11EdgeS002G030082P05LogArgument q11EdgeS002G030082P05LogK = q11EdgeS002G030082P05LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G030082P05LogArgument q11EdgeS002G030082P05LogK q11EdgeS002G030082P05LogDown q11EdgeS002G030082P05LogUp q11EdgeS002G030082P05LogY q11EdgeS002G030082P05LogH0 q11EdgeS002G030082P05LogP6 q11EdgeS002G030082P05LogPositive
    q11EdgeS002G030082P05LogDown_exact q11EdgeS002G030082P05LogUp_exact q11EdgeS002G030082P05LogY_exact q11EdgeS002G030082P05LogH0_exact q11EdgeS002G030082P05LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G030082P05LogDown = N3.frac (39972740781) (34359738368) := rfl
  have hBridge5 : q11EdgeS002G030082P05LogUp = N3.frac (1279127704993) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G030082P05LogY = N3.frac (5613002413) (74332479149) := rfl
  have hBridge7 : q11EdgeS002G030082P05LogH0 = N3.frac (17877917270178298217527996174874723806049170119667584987448820760371755221872239646026619876116910236834676783308) (17843885014567404791105326457263610311970413771761476077587707891506155391623938829935675629779587175050940768465) := rfl
  have hBridge8 : q11EdgeS002G030082P05LogP6 = N3.frac (978008765128764658032131734879687219924884575037161735575377909352000176731976220016459197462578679049195805961228081) (28454005587773536640664073534871884218641145987225327765413995773094430922506377849007662482795184824442048566948940605902903185201) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (34359738368 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 34359738367 rfl
  have hInt11 : (0 : Int) * 34359738368 < (39972740781 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 39972740780 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G030082P05LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (74332479149 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 74332479148 rfl
  have hInt15 : (0 : Int) * 74332479149 ≤ (5613002413 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5613002413 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS002G030082P05LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (74332479149 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (17843885014567404791105326457263610311970413771761476077587707891506155391623938829935675629779587175050940768465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1326380210782485177889879379547385353111002166794362365538750603064084049853040362325445065761818607155301867684758649236285 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (5613002413 : Int) * (17877917270178298217527996174874723806049170119667584987448820760371755221872239646026619876116910236834676783308 : Int) * (1326380210782485177889879379547385353111002166794362365538750603064084049853040362325445065761818607155301867684758649236285 : Int) = (100348792776925160835218241424626594696062535878341653292432805641971156837414231510861683226877978229457442266782882122204 : Int) * 74332479149 * 17843885014567404791105326457263610311970413771761476077587707891506155391623938829935675629779587175050940768465 := rfl
  have hBridge21 : (q11EdgeS002G030082P05LogY * q11EdgeS002G030082P05LogH0) = N3.frac (100348792776925160835218241424626594696062535878341653292432805641971156837414231510861683226877978229457442266782882122204) (1326380210782485177889879379547385353111002166794362365538750603064084049853040362325445065761818607155301867684758649236285) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1326380210782485177889879379547385353111002166794362365538750603064084049853040362325445065761818607155301867684758649236285 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1326380210782485177889879379547385353111002166794362365538750603064084049853040362325445065761818607155301867684758649236285 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (100348792776925160835218241424626594696062535878341653292432805641971156837414231510861683226877978229457442266782882122204 : Int) * (1326380210782485177889879379547385353111002166794362365538750603064084049853040362325445065761818607155301867684758649236285 : Int) = (200697585553850321670436482849253189392125071756683306584865611283942313674828463021723366453755956458914884533565764244408 : Int) * 1 * 1326380210782485177889879379547385353111002166794362365538750603064084049853040362325445065761818607155301867684758649236285 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS002G030082P05LogY * q11EdgeS002G030082P05LogH0)) = N3.frac (200697585553850321670436482849253189392125071756683306584865611283942313674828463021723366453755956458914884533565764244408) (1326380210782485177889879379547385353111002166794362365538750603064084049853040362325445065761818607155301867684758649236285) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (74332479149 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (28454005587773536640664073534871884218641145987225327765413995773094430922506377849007662482795184824442048566948940605902903185201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (2115056777058705901676149751544267058068485141208891696487326604156315921755226166280877541843602647200439800661577458135916977332519017873949 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (5613002413 : Int) * (978008765128764658032131734879687219924884575037161735575377909352000176731976220016459197462578679049195805961228081 : Int) * (2115056777058705901676149751544267058068485141208891696487326604156315921755226166280877541843602647200439800661577458135916977332519017873949 : Int) = (5489565558602906281243475259413560630123638798430068386455864148579672258373008977211004375073497602705488604569853003096359453 : Int) * 74332479149 * 28454005587773536640664073534871884218641145987225327765413995773094430922506377849007662482795184824442048566948940605902903185201 := rfl
  have hBridge31 : (q11EdgeS002G030082P05LogY * q11EdgeS002G030082P05LogP6) = N3.frac (5489565558602906281243475259413560630123638798430068386455864148579672258373008977211004375073497602705488604569853003096359453) (2115056777058705901676149751544267058068485141208891696487326604156315921755226166280877541843602647200439800661577458135916977332519017873949) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (74332479149 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (74332479149 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (5525317456436519764201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (5613002413 : Int) * (5613002413 : Int) * (5525317456436519764201 : Int) = (31505796088343822569 : Int) * 74332479149 * 74332479149 := rfl
  have hBridge36 : (q11EdgeS002G030082P05LogY * q11EdgeS002G030082P05LogY) = N3.frac (31505796088343822569) (5525317456436519764201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS002G030082P05LogY ^ 2) = (q11EdgeS002G030082P05LogY * q11EdgeS002G030082P05LogY) := pow_two q11EdgeS002G030082P05LogY
  have hBridge38 : (q11EdgeS002G030082P05LogY ^ 2) = N3.frac (31505796088343822569) (5525317456436519764201) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (5525317456436519764201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (5525317456436519764201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 5525317456436519764201 - (31505796088343822569 : Int) * 1) * (5525317456436519764201 : Int) = (5493811660348175941632 : Int) * 1 * 5525317456436519764201 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS002G030082P05LogY ^ 2)) = N3.frac (5493811660348175941632) (5525317456436519764201) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (2115056777058705901676149751544267058068485141208891696487326604156315921755226166280877541843602647200439800661577458135916977332519017873949 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5525317456436519764201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (2102996556436331449616114270619302440176407444589645248515090818030584172729956639968637568930017356363597745594626318067100069990072129159168 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (5493811660348175941632 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (5489565558602906281243475259413560630123638798430068386455864148579672258373008977211004375073497602705488604569853003096359453 : Int) * 5525317456436519764201 * (2102996556436331449616114270619302440176407444589645248515090818030584172729956639968637568930017356363597745594626318067100069990072129159168 : Int) = (5489565558602906281243475259413560630123638798430068386455864148579672258373008977211004375073497602705488604569853003096359453 : Int) * 2115056777058705901676149751544267058068485141208891696487326604156315921755226166280877541843602647200439800661577458135916977332519017873949 * (5493811660348175941632 : Int) := rfl
  have hBridge49 : ((q11EdgeS002G030082P05LogY * q11EdgeS002G030082P05LogP6) / ((1 : Rat) - (q11EdgeS002G030082P05LogY ^ 2))) = N3.frac (5489565558602906281243475259413560630123638798430068386455864148579672258373008977211004375073497602705488604569853003096359453) (2102996556436331449616114270619302440176407444589645248515090818030584172729956639968637568930017356363597745594626318067100069990072129159168) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (2102996556436331449616114270619302440176407444589645248515090818030584172729956639968637568930017356363597745594626318067100069990072129159168 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (1051498278218165724808057135309651220088203722294822624257545409015292086364978319984318784465008678181798872797313159033550034995036064579584 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (5489565558602906281243475259413560630123638798430068386455864148579672258373008977211004375073497602705488604569853003096359453 : Int) * (1051498278218165724808057135309651220088203722294822624257545409015292086364978319984318784465008678181798872797313159033550034995036064579584 : Int) = (5489565558602906281243475259413560630123638798430068386455864148579672258373008977211004375073497602705488604569853003096359453 : Int) * 1 * 2102996556436331449616114270619302440176407444589645248515090818030584172729956639968637568930017356363597745594626318067100069990072129159168 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS002G030082P05LogY * q11EdgeS002G030082P05LogP6) / ((1 : Rat) - (q11EdgeS002G030082P05LogY ^ 2)))) = N3.frac (5489565558602906281243475259413560630123638798430068386455864148579672258373008977211004375073497602705488604569853003096359453) (1051498278218165724808057135309651220088203722294822624257545409015292086364978319984318784465008678181798872797313159033550034995036064579584) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge60 : (q11EdgeS002G030082P05LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS002G030082P05LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge61 : (q11EdgeS002G030082P05LogK : Rat) = N3.frac (1) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS002G030082P05LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((1279127704993 : Int) * 34359738368 - (39972740781 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 34359738368 := rfl
  have hBridge70 : (q11EdgeS002G030082P05LogUp - q11EdgeS002G030082P05LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1279127704992 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (39972740781 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 34359738368 * (1279127704992 : Int) = (1 : Int) * 1099511627776 * (39972740781 : Int) := rfl
  have hBridge76 : ((q11EdgeS002G030082P05LogUp - q11EdgeS002G030082P05LogDown) / q11EdgeS002G030082P05LogDown) = N3.frac (1) (1279127704992) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (1326380210782485177889879379547385353111002166794362365538750603064084049853040362325445065761818607155301867684758649236285 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (1051498278218165724808057135309651220088203722294822624257545409015292086364978319984318784465008678181798872797313159033550034995036064579584 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (1214480511341981412153305991282647159201875299250520131017464947412662359751549959581888196057085023299977698080896698683750290419266654589419520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((200697585553850321670436482849253189392125071756683306584865611283942313674828463021723366453755956458914884533565764244408 : Int) * 1051498278218165724808057135309651220088203722294822624257545409015292086364978319984318784465008678181798872797313159033550034995036064579584 - (5489565558602906281243475259413560630123638798430068386455864148579672258373008977211004375073497602705488604569853003096359453 : Int) * 1326380210782485177889879379547385353111002166794362365538750603064084049853040362325445065761818607155301867684758649236285) * (1214480511341981412153305991282647159201875299250520131017464947412662359751549959581888196057085023299977698080896698683750290419266654589419520 : Int) = (183765789286571747205325704102813082413930373824103176061802522181705440804093716850795708222424846219095520830480331698354150698727169103230761 : Int) * 1326380210782485177889879379547385353111002166794362365538750603064084049853040362325445065761818607155301867684758649236285 * 1051498278218165724808057135309651220088203722294822624257545409015292086364978319984318784465008678181798872797313159033550034995036064579584 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS002G030082P05LogY * q11EdgeS002G030082P05LogH0)) - ((2 : Rat) * ((q11EdgeS002G030082P05LogY * q11EdgeS002G030082P05LogP6) / ((1 : Rat) - (q11EdgeS002G030082P05LogY ^ 2))))) = N3.frac (183765789286571747205325704102813082413930373824103176061802522181705440804093716850795708222424846219095520830480331698354150698727169103230761) (1214480511341981412153305991282647159201875299250520131017464947412662359751549959581888196057085023299977698080896698683750290419266654589419520) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS002G030082P05LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (1214480511341981412153305991282647159201875299250520131017464947412662359751549959581888196057085023299977698080896698683750290419266654589419520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (115821887144277707305269812706246105117976694035579693891283507100359188056139942129315204244335653619764108474816961162924794237066903552000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((183765789286571747205325704102813082413930373824103176061802522181705440804093716850795708222424846219095520830480331698354150698727169103230761 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 1214480511341981412153305991282647159201875299250520131017464947412662359751549959581888196057085023299977698080896698683750290419266654589419520) * (115821887144277707305269812706246105117976694035579693891283507100359188056139942129315204244335653619764108474816961162924794237066903552000000000000000000000 : Int) = (97806885868860897479639972626450545432850175521219963227774700564422840191646664674656534171876399901389483364575191194859741722899364604826053303456933614809 : Int) * 1214480511341981412153305991282647159201875299250520131017464947412662359751549959581888196057085023299977698080896698683750290419266654589419520 * 1000000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS002G030082P05LogY * q11EdgeS002G030082P05LogH0)) - ((2 : Rat) * ((q11EdgeS002G030082P05LogY * q11EdgeS002G030082P05LogP6) / ((1 : Rat) - (q11EdgeS002G030082P05LogY ^ 2))))) + ((q11EdgeS002G030082P05LogK : Rat) * L2.lo)) = N3.frac (97806885868860897479639972626450545432850175521219963227774700564422840191646664674656534171876399901389483364575191194859741722899364604826053303456933614809) (115821887144277707305269812706246105117976694035579693891283507100359188056139942129315204244335653619764108474816961162924794237066903552000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (1326380210782485177889879379547385353111002166794362365538750603064084049853040362325445065761818607155301867684758649236285 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1051498278218165724808057135309651220088203722294822624257545409015292086364978319984318784465008678181798872797313159033550034995036064579584 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1214480511341981412153305991282647159201875299250520131017464947412662359751549959581888196057085023299977698080896698683750290419266654589419520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((200697585553850321670436482849253189392125071756683306584865611283942313674828463021723366453755956458914884533565764244408 : Int) * 1051498278218165724808057135309651220088203722294822624257545409015292086364978319984318784465008678181798872797313159033550034995036064579584 + (5489565558602906281243475259413560630123638798430068386455864148579672258373008977211004375073497602705488604569853003096359453 : Int) * 1326380210782485177889879379547385353111002166794362365538750603064084049853040362325445065761818607155301867684758649236285) * (1214480511341981412153305991282647159201875299250520131017464947412662359751549959581888196057085023299977698080896698683750290419266654589419520 : Int) = (183765789286584428101766076816322754841779619149158761667426895639678153850276935893712549873162203639201940609942581377030707059164321693567191 : Int) * 1326380210782485177889879379547385353111002166794362365538750603064084049853040362325445065761818607155301867684758649236285 * 1051498278218165724808057135309651220088203722294822624257545409015292086364978319984318784465008678181798872797313159033550034995036064579584 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS002G030082P05LogY * q11EdgeS002G030082P05LogH0)) + ((2 : Rat) * ((q11EdgeS002G030082P05LogY * q11EdgeS002G030082P05LogP6) / ((1 : Rat) - (q11EdgeS002G030082P05LogY ^ 2))))) = N3.frac (183765789286584428101766076816322754841779619149158761667426895639678153850276935893712549873162203639201940609942581377030707059164321693567191) (1214480511341981412153305991282647159201875299250520131017464947412662359751549959581888196057085023299977698080896698683750290419266654589419520) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (1214480511341981412153305991282647159201875299250520131017464947412662359751549959581888196057085023299977698080896698683750290419266654589419520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1279127704992 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1214480511341981412153305991282647159201875299250520131017464947412662359751549959581888196057085023299977698080896698683750290419266654589419520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((183765789286584428101766076816322754841779619149158761667426895639678153850276935893712549873162203639201940609942581377030707059164321693567191 : Int) * 1279127704992 + (1 : Int) * 1214480511341981412153305991282647159201875299250520131017464947412662359751549959581888196057085023299977698080896698683750290419266654589419520) * (1214480511341981412153305991282647159201875299250520131017464947412662359751549959581888196057085023299977698080896698683750290419266654589419520 : Int) = (183765789287533888039661470217763050545869751044812289361454716225871842393753688958098223533554833150217203983811963562816333331851484935489751 : Int) * 1214480511341981412153305991282647159201875299250520131017464947412662359751549959581888196057085023299977698080896698683750290419266654589419520 * 1279127704992 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS002G030082P05LogY * q11EdgeS002G030082P05LogH0)) + ((2 : Rat) * ((q11EdgeS002G030082P05LogY * q11EdgeS002G030082P05LogP6) / ((1 : Rat) - (q11EdgeS002G030082P05LogY ^ 2))))) + ((q11EdgeS002G030082P05LogUp - q11EdgeS002G030082P05LogDown) / q11EdgeS002G030082P05LogDown)) = N3.frac (183765789287533888039661470217763050545869751044812289361454716225871842393753688958098223533554833150217203983811963562816333331851484935489751) (1214480511341981412153305991282647159201875299250520131017464947412662359751549959581888196057085023299977698080896698683750290419266654589419520) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS002G030082P05LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (1214480511341981412153305991282647159201875299250520131017464947412662359751549959581888196057085023299977698080896698683750290419266654589419520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (115821887144277707305269812706246105117976694035579693891283507100359188056139942129315204244335653619764108474816961162924794237066903552000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((183765789287533888039661470217763050545869751044812289361454716225871842393753688958098223533554833150217203983811963562816333331851484935489751 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 1214480511341981412153305991282647159201875299250520131017464947412662359751549959581888196057085023299977698080896698683750290419266654589419520) * (115821887144277707305269812706246105117976694035579693891283507100359188056139942129315204244335653619764108474816961162924794237066903552000000000000000000000 : Int) = (97806885868952654380002964591390802461820196121728820998585215905553756951202236903537910216233846275396095317298571940534081048919148819889409730689605987111 : Int) * 1214480511341981412153305991282647159201875299250520131017464947412662359751549959581888196057085023299977698080896698683750290419266654589419520 * 500000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS002G030082P05LogY * q11EdgeS002G030082P05LogH0)) + ((2 : Rat) * ((q11EdgeS002G030082P05LogY * q11EdgeS002G030082P05LogP6) / ((1 : Rat) - (q11EdgeS002G030082P05LogY ^ 2))))) + ((q11EdgeS002G030082P05LogUp - q11EdgeS002G030082P05LogDown) / q11EdgeS002G030082P05LogDown)) + ((q11EdgeS002G030082P05LogK : Rat) * L2.hi)) = N3.frac (97806885868952654380002964591390802461820196121728820998585215905553756951202236903537910216233846275396095317298571940534081048919148819889409730689605987111) (115821887144277707305269812706246105117976694035579693891283507100359188056139942129315204244335653619764108474816961162924794237066903552000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (115821887144277707305269812706246105117976694035579693891283507100359188056139942129315204244335653619764108474816961162924794237066903552000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (928492972622 : Int) * 115821887144277707305269812706246105117976694035579693891283507100359188056139942129315204244335653619764108474816961162924794237066903552000000000000000000000 ≤ (97806885868860897479639972626450545432850175521219963227774700564422840191646664674656534171876399901389483364575191194859741722899364604826053303456933614809 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 92482405798388515561088594336470335252303583818786069205596770894847387797917022990106380901365170145278827897888768754079253598962299673675166732215369334784 rfl
  have hInt114 : (97806885868860897479639972626450545432850175521219963227774700564422840191646664674656534171876399901389483364575191194859741722899364604826053303456933614809 : Int) * 1099511627776 < ((928492972622 : Int)+1) * 115821887144277707305269812706246105117976694035579693891283507100359188056139942129315204244335653619764108474816961162924794237066903552000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 23339481345889191744181218369775769865673110216793624685686736205511800258222919139208823342970483474485280576928192408845540638104603878324833267784630665215 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS002G030082P05LogY * q11EdgeS002G030082P05LogH0)) - ((2 : Rat) * ((q11EdgeS002G030082P05LogY * q11EdgeS002G030082P05LogP6) / ((1 : Rat) - (q11EdgeS002G030082P05LogY ^ 2))))) + ((q11EdgeS002G030082P05LogK : Rat) * L2.lo))) = N3.frac (928492972622) 1099511627776 := root129_rdn_cert (928492972622 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (115821887144277707305269812706246105117976694035579693891283507100359188056139942129315204244335653619764108474816961162924794237066903552000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((928492972624 : Int)-1) * 115821887144277707305269812706246105117976694035579693891283507100359188056139942129315204244335653619764108474816961162924794237066903552000000000000000000000 < (97806885868952654380002964591390802461820196121728820998585215905553756951202236903537910216233846275396095317298571940534081048919148819889409730689605987111 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 77548297531904348896889510144877169304074111273542836898587474812594623450279295003019019327668319651177039353281310736538152846476880398342461892490885595135 rfl
  have hInt118 : (97806885868952654380002964591390802461820196121728820998585215905553756951202236903537910216233846275396095317298571940534081048919148819889409730689605987111 : Int) * 1099511627776 ≤ (928492972624 : Int) * 115821887144277707305269812706246105117976694035579693891283507100359188056139942129315204244335653619764108474816961162924794237066903552000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 38273589612373358408380302561368935813902582762036856992696032287764564605860647126296184916667333968587069121535650426386641390590023153657538107509114404864 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS002G030082P05LogY * q11EdgeS002G030082P05LogH0)) + ((2 : Rat) * ((q11EdgeS002G030082P05LogY * q11EdgeS002G030082P05LogP6) / ((1 : Rat) - (q11EdgeS002G030082P05LogY ^ 2))))) + ((q11EdgeS002G030082P05LogUp - q11EdgeS002G030082P05LogDown) / q11EdgeS002G030082P05LogDown)) + ((q11EdgeS002G030082P05LogK : Rat) * L2.hi))) = N3.frac (928492972624) 1099511627776 := root129_rup_cert (928492972624 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS002G030082P05LogPositive.lo = N3.frac (464246486311) (549755813888) := rfl
  have hBridge121 : q11EdgeS002G030082P05LogPositive.hi = N3.frac (58030810789) (68719476736) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (928492972622 : Int) * 549755813888 = (464246486311 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS002G030082P05LogY * q11EdgeS002G030082P05LogH0)) - ((2 : Rat) * ((q11EdgeS002G030082P05LogY * q11EdgeS002G030082P05LogP6) / ((1 : Rat) - (q11EdgeS002G030082P05LogY ^ 2))))) + ((q11EdgeS002G030082P05LogK : Rat) * L2.lo))) = q11EdgeS002G030082P05LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (928492972624 : Int) * 68719476736 = (58030810789 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS002G030082P05LogY * q11EdgeS002G030082P05LogH0)) + ((2 : Rat) * ((q11EdgeS002G030082P05LogY * q11EdgeS002G030082P05LogP6) / ((1 : Rat) - (q11EdgeS002G030082P05LogY ^ 2))))) + ((q11EdgeS002G030082P05LogUp - q11EdgeS002G030082P05LogDown) / q11EdgeS002G030082P05LogDown)) + ((q11EdgeS002G030082P05LogK : Rat) * L2.hi))) = q11EdgeS002G030082P05LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS002G030082P05LogValue : QI := ⟨((464246486311 : Rat) / 549755813888), ((58030810789 : Rat) / 68719476736)⟩
theorem q11EdgeS002G030082P05LogValue_exact : logI q11EdgeS002G030082P05LogArgument = q11EdgeS002G030082P05LogValue := by
  refine q11LogI082_exact q11EdgeS002G030082P05LogArgument q11EdgeS002G030082P05LogK q11EdgeS002G030082P05LogPositive q11EdgeS002G030082P05LogValue q11EdgeS002G030082P05LogK_exact q11EdgeS002G030082P05LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G030082P05LogArgument = N3.frac (57627617339509213769351837862361292615609) (24767751921301621904721737785603506250000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (24767751921301621904721737785603506250000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 24767751921301621904721737785603506249999 rfl
  have hInt7 : (0 : Int) * 24767751921301621904721737785603506250000 < (57627617339509213769351837862361292615609 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 57627617339509213769351837862361292615608 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G030082P05LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G030082P05LogPositive.lo = N3.frac (464246486311) (549755813888) := rfl
  have hBridge10 : q11EdgeS002G030082P05LogPositive.hi = N3.frac (58030810789) (68719476736) := rfl
  have hBridge11 : q11EdgeS002G030082P05LogValue.lo = N3.frac (464246486311) (549755813888) := rfl
  have hBridge12 : q11EdgeS002G030082P05LogValue.hi = N3.frac (58030810789) (68719476736) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (464246486311 : Int) * 549755813888 = (464246486311 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS002G030082P05LogPositive.lo = q11EdgeS002G030082P05LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (58030810789 : Int) * 68719476736 = (58030810789 : Int) * 68719476736 := rfl
  have hBridge20 : q11EdgeS002G030082P05LogPositive.hi = q11EdgeS002G030082P05LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G030082P05AtanMagnitude : Rat := ((238125094620201048853 : Rat) / 30398300143750000000)
def q11EdgeS002G030082P05AtanReduced : Rat := ((30398300143750000000 : Rat) / 238125094620201048853)
def q11EdgeS002G030082P05AtanRatio : Rat := ((-116531894045201048853 : Rat) / 982898678624554195412)
def q11EdgeS002G030082P05AtanDown : Rat := ((-130357457281 : Rat) / 1099511627776)
def q11EdgeS002G030082P05AtanUp : Rat := ((-1018417635 : Rat) / 8589934592)
def q11EdgeS002G030082P05AtanIndex : Nat := 1
theorem q11EdgeS002G030082P05AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G030082P05AtanArgument = q11EdgeS002G030082P05AtanMagnitude := by
  have hBridge1 : q11EdgeS002G030082P05AtanArgument = N3.frac (238125094620201048853) (30398300143750000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (30398300143750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 30398300143749999999 rfl
  have hInt5 : (0 : Int) * 30398300143750000000 ≤ (238125094620201048853 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 238125094620201048853 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G030082P05AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G030082P05AtanMagnitude = N3.frac (238125094620201048853) (30398300143750000000) := rfl
  have hInt8 : (30398300143750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (30398300143750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (238125094620201048853 : Int) * 30398300143750000000 = (238125094620201048853 : Int) * 30398300143750000000 := rfl
  have hBridge11 : q11EdgeS002G030082P05AtanArgument = q11EdgeS002G030082P05AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G030082P05AtanReduced_exact : q11AtanPArg082 q11EdgeS002G030082P05AtanMagnitude = q11EdgeS002G030082P05AtanReduced := by
  have hBridge1 : q11EdgeS002G030082P05AtanMagnitude = N3.frac (238125094620201048853) (30398300143750000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (30398300143750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 30398300143749999999 rfl
  have hInt5 : (1 : Int) * 30398300143750000000 < (238125094620201048853 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 207726794476451048852 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G030082P05AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (30398300143750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (238125094620201048853 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (238125094620201048853 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 30398300143750000000 * (238125094620201048853 : Int) = (30398300143750000000 : Int) * 1 * (238125094620201048853 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G030082P05AtanMagnitude) = N3.frac (30398300143750000000) (238125094620201048853) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G030082P05AtanReduced = N3.frac (30398300143750000000) (238125094620201048853) := rfl
  have hInt14 : (238125094620201048853 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (238125094620201048853 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (30398300143750000000 : Int) * 238125094620201048853 = (30398300143750000000 : Int) * 238125094620201048853 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G030082P05AtanMagnitude) = q11EdgeS002G030082P05AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G030082P05AtanIndex_exact : atIdx q11EdgeS002G030082P05AtanReduced = q11EdgeS002G030082P05AtanIndex := by
  have hBridge1 : q11EdgeS002G030082P05AtanReduced = N3.frac (30398300143750000000) (238125094620201048853) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (238125094620201048853 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 238125094620201048852 rfl
  have hInt12 : (1 : Int) * 238125094620201048853 ≤ (30398300143750000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5061306529798951147 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS002G030082P05AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (238125094620201048853 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 238125094620201048852 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (30398300143750000000 : Int) * 8 < (3 : Int) * 238125094620201048853 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 471188882710603146558 rfl
  have hBridge25 : q11EdgeS002G030082P05AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS002G030082P05AtanIndex]
theorem q11EdgeS002G030082P05AtanRatio_exact : (q11EdgeS002G030082P05AtanReduced - (q11EdgeS002G030082P05AtanIndex : Rat) / 4) / (1 + q11EdgeS002G030082P05AtanReduced * ((q11EdgeS002G030082P05AtanIndex : Rat) / 4)) = q11EdgeS002G030082P05AtanRatio := by
  have hBridge1 : q11EdgeS002G030082P05AtanReduced = N3.frac (30398300143750000000) (238125094620201048853) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS002G030082P05AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS002G030082P05AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS002G030082P05AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G030082P05AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (238125094620201048853 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (952500378480804195412 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((30398300143750000000 : Int) * 4 - (1 : Int) * 238125094620201048853) * (952500378480804195412 : Int) = (-116531894045201048853 : Int) * 238125094620201048853 * 4 := rfl
  have hBridge16 : (q11EdgeS002G030082P05AtanReduced - ((q11EdgeS002G030082P05AtanIndex : Rat) / (4 : Rat))) = N3.frac (-116531894045201048853) (952500378480804195412) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (238125094620201048853 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (238125094620201048853 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (30398300143750000000 : Int) * (1 : Int) * (238125094620201048853 : Int) = (7599575035937500000 : Int) * 238125094620201048853 * 4 := rfl
  have hBridge22 : (q11EdgeS002G030082P05AtanReduced * ((q11EdgeS002G030082P05AtanIndex : Rat) / (4 : Rat))) = N3.frac (7599575035937500000) (238125094620201048853) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (238125094620201048853 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (238125094620201048853 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 238125094620201048853 + (7599575035937500000 : Int) * 1) * (238125094620201048853 : Int) = (245724669656138548853 : Int) * 1 * 238125094620201048853 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G030082P05AtanReduced * ((q11EdgeS002G030082P05AtanIndex : Rat) / (4 : Rat)))) = N3.frac (245724669656138548853) (238125094620201048853) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (952500378480804195412 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (238125094620201048853 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (982898678624554195412 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (245724669656138548853 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-116531894045201048853 : Int) * 238125094620201048853 * (982898678624554195412 : Int) = (-116531894045201048853 : Int) * 952500378480804195412 * (245724669656138548853 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G030082P05AtanReduced - ((q11EdgeS002G030082P05AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G030082P05AtanReduced * ((q11EdgeS002G030082P05AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-116531894045201048853) (982898678624554195412) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G030082P05AtanRatio = N3.frac (-116531894045201048853) (982898678624554195412) := rfl
  have hInt35 : (982898678624554195412 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (982898678624554195412 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-116531894045201048853 : Int) * 982898678624554195412 = (-116531894045201048853 : Int) * 982898678624554195412 := rfl
  have hBridge38 : ((q11EdgeS002G030082P05AtanReduced - ((q11EdgeS002G030082P05AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G030082P05AtanReduced * ((q11EdgeS002G030082P05AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G030082P05AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G030082P05AtanDown_exact : rdn q11EdgeS002G030082P05AtanRatio = q11EdgeS002G030082P05AtanDown := by
  have hBridge1 : q11EdgeS002G030082P05AtanRatio = N3.frac (-116531894045201048853) (982898678624554195412) := rfl
  have hInt2 : 0 < (982898678624554195412 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-130357457281 : Int) * 982898678624554195412 ≤ (-116531894045201048853 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 892304820544588453844 rfl
  have hInt4 : (-116531894045201048853 : Int) * 1099511627776 < ((-130357457281 : Int)+1) * 982898678624554195412 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 90593858079965741567 rfl
  have hBridge5 : (rdn q11EdgeS002G030082P05AtanRatio) = N3.frac (-130357457281) 1099511627776 := root129_rdn_cert (-130357457281 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G030082P05AtanDown = N3.frac (-130357457281) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-130357457281 : Int) * 1099511627776 = (-130357457281 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G030082P05AtanRatio) = q11EdgeS002G030082P05AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G030082P05AtanUp_exact : rup q11EdgeS002G030082P05AtanRatio = q11EdgeS002G030082P05AtanUp := by
  have hBridge1 : q11EdgeS002G030082P05AtanRatio = N3.frac (-116531894045201048853) (982898678624554195412) := rfl
  have hInt2 : 0 < (982898678624554195412 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-130357457280 : Int)-1) * 982898678624554195412 < (-116531894045201048853 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 892304820544588453843 rfl
  have hInt4 : (-116531894045201048853 : Int) * 1099511627776 ≤ (-130357457280 : Int) * 982898678624554195412 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 90593858079965741568 rfl
  have hBridge5 : (rup q11EdgeS002G030082P05AtanRatio) = N3.frac (-130357457280) 1099511627776 := root129_rup_cert (-130357457280 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G030082P05AtanUp = N3.frac (-1018417635) (8589934592) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-130357457280 : Int) * 8589934592 = (-1018417635 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G030082P05AtanRatio) = q11EdgeS002G030082P05AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G030082P05AtanH0 : Rat := ((8905922885784578424928154125185300205029737281899304687417425691020508684989260580573796368210273536642255180679961849539013 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS002G030082P05AtanH1 : Rat := ((2446464937548233565924499123873723032805614446589163535079028667592817376662811631109932484794402107 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS002G030082P05AtanH2 : Rat := ((1212264351217978491971460604778998467147084109171939572940406611034287229893 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS002G030082P05AtanH3 : Rat := ((143125015754718799695280703653962011486336072038975 : Rat) / (693 * 2 ^ 160))
def q11EdgeS002G030082P05AtanH4 : Rat := ((13145246415742011262551287 : Rat) / (99 * 2 ^ 80))
def q11EdgeS002G030082P05AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G030082P05AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G030082P05AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G030082P05AtanP1 : Rat := ((16993066668767739912961 : Rat) / (1 * 2 ^ 80))
def q11EdgeS002G030082P05AtanP2 : Rat := ((288764314809185133273851005141849363855787521 : Rat) / (1 * 2 ^ 160))
def q11EdgeS002G030082P05AtanP3 : Rat := ((4906991253113518558394861829017258592479672676060665558728649959681 : Rat) / (1 * 2 ^ 240))
def q11EdgeS002G030082P05AtanP4 : Rat := ((83384829507218176472424899187413221601082252595074030721408003410908809166770527099325441 : Rat) / (1 * 2 ^ 320))
def q11EdgeS002G030082P05AtanP5 : Rat := ((1416963966979989921765444882841068531250602245678464506115110289513750013217481017523942440150196793875152940801 : Rat) / (1 * 2 ^ 400))
def q11EdgeS002G030082P05AtanP6 : Rat := ((24078563158132579155206399893362586653708170172543235720861778310196877903208738059969131647624395336374814030024381497739122925621761 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS002G030082P05AtanH6_exact : hsum (-q11EdgeS002G030082P05AtanDown ^ 2) 6 0 = q11EdgeS002G030082P05AtanH6 := by
  have hBridge1 : q11EdgeS002G030082P05AtanDown = N3.frac (-130357457281) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-130357457281 : Int) * (-130357457281 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (16993066668767739912961 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G030082P05AtanDown * q11EdgeS002G030082P05AtanDown) = N3.frac (16993066668767739912961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G030082P05AtanDown ^ 2) = (q11EdgeS002G030082P05AtanDown * q11EdgeS002G030082P05AtanDown) := pow_two q11EdgeS002G030082P05AtanDown
  have hBridge8 : (q11EdgeS002G030082P05AtanDown ^ 2) = N3.frac (16993066668767739912961) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G030082P05AtanDown ^ 2)) = N3.frac (-16993066668767739912961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (16993066668767739912961) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G030082P05AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G030082P05AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G030082P05AtanH5_exact : hsum (-q11EdgeS002G030082P05AtanDown ^ 2) 5 1 = q11EdgeS002G030082P05AtanH5 := by
  have hBridge1 : q11EdgeS002G030082P05AtanDown = N3.frac (-130357457281) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-130357457281 : Int) * (-130357457281 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (16993066668767739912961 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G030082P05AtanDown * q11EdgeS002G030082P05AtanDown) = N3.frac (16993066668767739912961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G030082P05AtanDown ^ 2) = (q11EdgeS002G030082P05AtanDown * q11EdgeS002G030082P05AtanDown) := pow_two q11EdgeS002G030082P05AtanDown
  have hBridge8 : (q11EdgeS002G030082P05AtanDown ^ 2) = N3.frac (16993066668767739912961) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G030082P05AtanDown ^ 2)) = N3.frac (-16993066668767739912961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (16993066668767739912961) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G030082P05AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G030082P05AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-16993066668767739912961 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G030082P05AtanDown ^ 2)) * q11EdgeS002G030082P05AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G030082P05AtanDown ^ 2)) * q11EdgeS002G030082P05AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G030082P05AtanDown ^ 2)) * q11EdgeS002G030082P05AtanH6)) = q11EdgeS002G030082P05AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G030082P05AtanDown ^ 2) 5 0 q11EdgeS002G030082P05AtanH6 q11EdgeS002G030082P05AtanH5 q11EdgeS002G030082P05AtanH6_exact hBridge33
private theorem root158SharedFracBridge_7ccf2baae171d334 : q11EdgeS002G030082P05AtanH4 = N3.frac (13145246415742011262551287) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS002G030082P05AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G030082P05AtanH4_exact : hsum (-q11EdgeS002G030082P05AtanDown ^ 2) 4 2 = q11EdgeS002G030082P05AtanH4 := by
  have hBridge1 : q11EdgeS002G030082P05AtanDown = N3.frac (-130357457281) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-130357457281 : Int) * (-130357457281 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (16993066668767739912961 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G030082P05AtanDown * q11EdgeS002G030082P05AtanDown) = N3.frac (16993066668767739912961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G030082P05AtanDown ^ 2) = (q11EdgeS002G030082P05AtanDown * q11EdgeS002G030082P05AtanDown) := pow_two q11EdgeS002G030082P05AtanDown
  have hBridge8 : (q11EdgeS002G030082P05AtanDown ^ 2) = N3.frac (16993066668767739912961) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G030082P05AtanDown ^ 2)) = N3.frac (-16993066668767739912961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (16993066668767739912961) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G030082P05AtanH4 = N3.frac (13145246415742011262551287) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_7ccf2baae171d334
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G030082P05AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-16993066668767739912961 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-16993066668767739912961 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G030082P05AtanDown ^ 2)) * q11EdgeS002G030082P05AtanH5) = N3.frac (-16993066668767739912961) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-16993066668767739912961 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13145246415742011262551287 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G030082P05AtanDown ^ 2)) * q11EdgeS002G030082P05AtanH5)) = N3.frac (13145246415742011262551287) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13145246415742011262551287 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13145246415742011262551287 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G030082P05AtanDown ^ 2)) * q11EdgeS002G030082P05AtanH5)) = q11EdgeS002G030082P05AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G030082P05AtanDown ^ 2) 4 1 q11EdgeS002G030082P05AtanH5 q11EdgeS002G030082P05AtanH4 q11EdgeS002G030082P05AtanH5_exact hBridge33
private theorem root158SharedFracBridge_13352d0df13f4cc0 : q11EdgeS002G030082P05AtanH3 = N3.frac (143125015754718799695280703653962011486336072038975) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS002G030082P05AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G030082P05AtanH3_exact : hsum (-q11EdgeS002G030082P05AtanDown ^ 2) 3 3 = q11EdgeS002G030082P05AtanH3 := by
  have hBridge1 : q11EdgeS002G030082P05AtanDown = N3.frac (-130357457281) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-130357457281 : Int) * (-130357457281 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (16993066668767739912961 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G030082P05AtanDown * q11EdgeS002G030082P05AtanDown) = N3.frac (16993066668767739912961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G030082P05AtanDown ^ 2) = (q11EdgeS002G030082P05AtanDown * q11EdgeS002G030082P05AtanDown) := pow_two q11EdgeS002G030082P05AtanDown
  have hBridge8 : (q11EdgeS002G030082P05AtanDown ^ 2) = N3.frac (16993066668767739912961) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G030082P05AtanDown ^ 2)) = N3.frac (-16993066668767739912961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (16993066668767739912961) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G030082P05AtanH3 = N3.frac (143125015754718799695280703653962011486336072038975) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_13352d0df13f4cc0
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G030082P05AtanH4 = N3.frac (13145246415742011262551287) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_7ccf2baae171d334
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-16993066668767739912961 : Int) * (13145246415742011262551287 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-223378048720084172412013540707143922800178530807 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G030082P05AtanDown ^ 2)) * q11EdgeS002G030082P05AtanH4) = N3.frac (-223378048720084172412013540707143922800178530807) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-223378048720084172412013540707143922800178530807 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (143125015754718799695280703653962011486336072038975 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G030082P05AtanDown ^ 2)) * q11EdgeS002G030082P05AtanH4)) = N3.frac (143125015754718799695280703653962011486336072038975) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (143125015754718799695280703653962011486336072038975 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (143125015754718799695280703653962011486336072038975 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G030082P05AtanDown ^ 2)) * q11EdgeS002G030082P05AtanH4)) = q11EdgeS002G030082P05AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G030082P05AtanDown ^ 2) 3 2 q11EdgeS002G030082P05AtanH4 q11EdgeS002G030082P05AtanH3 q11EdgeS002G030082P05AtanH4_exact hBridge33
private theorem root158SharedFracBridge_399f18b361049825 : q11EdgeS002G030082P05AtanH2 = N3.frac (1212264351217978491971460604778998467147084109171939572940406611034287229893) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS002G030082P05AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G030082P05AtanH2_exact : hsum (-q11EdgeS002G030082P05AtanDown ^ 2) 2 4 = q11EdgeS002G030082P05AtanH2 := by
  have hBridge1 : q11EdgeS002G030082P05AtanDown = N3.frac (-130357457281) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-130357457281 : Int) * (-130357457281 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (16993066668767739912961 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G030082P05AtanDown * q11EdgeS002G030082P05AtanDown) = N3.frac (16993066668767739912961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G030082P05AtanDown ^ 2) = (q11EdgeS002G030082P05AtanDown * q11EdgeS002G030082P05AtanDown) := pow_two q11EdgeS002G030082P05AtanDown
  have hBridge8 : (q11EdgeS002G030082P05AtanDown ^ 2) = N3.frac (16993066668767739912961) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G030082P05AtanDown ^ 2)) = N3.frac (-16993066668767739912961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (16993066668767739912961) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G030082P05AtanH2 = N3.frac (1212264351217978491971460604778998467147084109171939572940406611034287229893) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_399f18b361049825
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G030082P05AtanH3 = N3.frac (143125015754718799695280703653962011486336072038975) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_13352d0df13f4cc0
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-16993066668767739912961 : Int) * (143125015754718799695280703653962011486336072038975 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-2432132934688369685952912647168812864272446272572873007573297292299654975 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G030082P05AtanDown ^ 2)) * q11EdgeS002G030082P05AtanH3) = N3.frac (-2432132934688369685952912647168812864272446272572873007573297292299654975) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-2432132934688369685952912647168812864272446272572873007573297292299654975 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1212264351217978491971460604778998467147084109171939572940406611034287229893 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G030082P05AtanDown ^ 2)) * q11EdgeS002G030082P05AtanH3)) = N3.frac (1212264351217978491971460604778998467147084109171939572940406611034287229893) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1212264351217978491971460604778998467147084109171939572940406611034287229893 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1212264351217978491971460604778998467147084109171939572940406611034287229893 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G030082P05AtanDown ^ 2)) * q11EdgeS002G030082P05AtanH3)) = q11EdgeS002G030082P05AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G030082P05AtanDown ^ 2) 2 3 q11EdgeS002G030082P05AtanH3 q11EdgeS002G030082P05AtanH2 q11EdgeS002G030082P05AtanH3_exact hBridge33
private theorem root158SharedFracBridge_f663d5c08ac12eee : q11EdgeS002G030082P05AtanH1 = N3.frac (2446464937548233565924499123873723032805614446589163535079028667592817376662811631109932484794402107) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS002G030082P05AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G030082P05AtanH1_exact : hsum (-q11EdgeS002G030082P05AtanDown ^ 2) 1 5 = q11EdgeS002G030082P05AtanH1 := by
  have hBridge1 : q11EdgeS002G030082P05AtanDown = N3.frac (-130357457281) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-130357457281 : Int) * (-130357457281 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (16993066668767739912961 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G030082P05AtanDown * q11EdgeS002G030082P05AtanDown) = N3.frac (16993066668767739912961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G030082P05AtanDown ^ 2) = (q11EdgeS002G030082P05AtanDown * q11EdgeS002G030082P05AtanDown) := pow_two q11EdgeS002G030082P05AtanDown
  have hBridge8 : (q11EdgeS002G030082P05AtanDown ^ 2) = N3.frac (16993066668767739912961) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G030082P05AtanDown ^ 2)) = N3.frac (-16993066668767739912961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (16993066668767739912961) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G030082P05AtanH1 = N3.frac (2446464937548233565924499123873723032805614446589163535079028667592817376662811631109932484794402107) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_f663d5c08ac12eee
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G030082P05AtanH2 = N3.frac (1212264351217978491971460604778998467147084109171939572940406611034287229893) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_399f18b361049825
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-16993066668767739912961 : Int) * (1212264351217978491971460604778998467147084109171939572940406611034287229893 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-20600088940417579241750946752109659560509276732770414209804389441846406613828204166588725617343173 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G030082P05AtanDown ^ 2)) * q11EdgeS002G030082P05AtanH2) = N3.frac (-20600088940417579241750946752109659560509276732770414209804389441846406613828204166588725617343173) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-20600088940417579241750946752109659560509276732770414209804389441846406613828204166588725617343173 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2446464937548233565924499123873723032805614446589163535079028667592817376662811631109932484794402107 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G030082P05AtanDown ^ 2)) * q11EdgeS002G030082P05AtanH2)) = N3.frac (2446464937548233565924499123873723032805614446589163535079028667592817376662811631109932484794402107) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2446464937548233565924499123873723032805614446589163535079028667592817376662811631109932484794402107 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2446464937548233565924499123873723032805614446589163535079028667592817376662811631109932484794402107 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G030082P05AtanDown ^ 2)) * q11EdgeS002G030082P05AtanH2)) = q11EdgeS002G030082P05AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G030082P05AtanDown ^ 2) 1 4 q11EdgeS002G030082P05AtanH2 q11EdgeS002G030082P05AtanH1 q11EdgeS002G030082P05AtanH2_exact hBridge33
private theorem root158SharedFracBridge_d88bd334756c8e49 : q11EdgeS002G030082P05AtanH0 = N3.frac (8905922885784578424928154125185300205029737281899304687417425691020508684989260580573796368210273536642255180679961849539013) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS002G030082P05AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G030082P05AtanH0_exact : hsum (-q11EdgeS002G030082P05AtanDown ^ 2) 0 6 = q11EdgeS002G030082P05AtanH0 := by
  have hBridge1 : q11EdgeS002G030082P05AtanDown = N3.frac (-130357457281) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-130357457281 : Int) * (-130357457281 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (16993066668767739912961 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G030082P05AtanDown * q11EdgeS002G030082P05AtanDown) = N3.frac (16993066668767739912961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G030082P05AtanDown ^ 2) = (q11EdgeS002G030082P05AtanDown * q11EdgeS002G030082P05AtanDown) := pow_two q11EdgeS002G030082P05AtanDown
  have hBridge8 : (q11EdgeS002G030082P05AtanDown ^ 2) = N3.frac (16993066668767739912961) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G030082P05AtanDown ^ 2)) = N3.frac (-16993066668767739912961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (16993066668767739912961) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G030082P05AtanH0 = N3.frac (8905922885784578424928154125185300205029737281899304687417425691020508684989260580573796368210273536642255180679961849539013) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_d88bd334756c8e49
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G030082P05AtanH1 = N3.frac (2446464937548233565924499123873723032805614446589163535079028667592817376662811631109932484794402107) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_f663d5c08ac12eee
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-16993066668767739912961 : Int) * (2446464937548233565924499123873723032805614446589163535079028667592817376662811631109932484794402107 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-41572941786559838229605805805135939522693290253954784540808979392835325299094158817924780905404049283149310205608215008827 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G030082P05AtanDown ^ 2)) * q11EdgeS002G030082P05AtanH1) = N3.frac (-41572941786559838229605805805135939522693290253954784540808979392835325299094158817924780905404049283149310205608215008827) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-41572941786559838229605805805135939522693290253954784540808979392835325299094158817924780905404049283149310205608215008827 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8905922885784578424928154125185300205029737281899304687417425691020508684989260580573796368210273536642255180679961849539013 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G030082P05AtanDown ^ 2)) * q11EdgeS002G030082P05AtanH1)) = N3.frac (8905922885784578424928154125185300205029737281899304687417425691020508684989260580573796368210273536642255180679961849539013) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8905922885784578424928154125185300205029737281899304687417425691020508684989260580573796368210273536642255180679961849539013 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8905922885784578424928154125185300205029737281899304687417425691020508684989260580573796368210273536642255180679961849539013 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G030082P05AtanDown ^ 2)) * q11EdgeS002G030082P05AtanH1)) = q11EdgeS002G030082P05AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G030082P05AtanDown ^ 2) 0 5 q11EdgeS002G030082P05AtanH1 q11EdgeS002G030082P05AtanH0 q11EdgeS002G030082P05AtanH1_exact hBridge33
theorem q11EdgeS002G030082P05AtanP0_exact : (q11EdgeS002G030082P05AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G030082P05AtanP0 := by
  have hBridge1 : q11EdgeS002G030082P05AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G030082P05AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_3c86e6292e9a101e : q11EdgeS002G030082P05AtanP1 = N3.frac (16993066668767739912961) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS002G030082P05AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G030082P05AtanP1_exact : (q11EdgeS002G030082P05AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G030082P05AtanP1 := by
  have hBridge1 : q11EdgeS002G030082P05AtanP1 = N3.frac (16993066668767739912961) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_3c86e6292e9a101e
  have hBridge2 : q11EdgeS002G030082P05AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G030082P05AtanDown = N3.frac (-130357457281) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-130357457281 : Int) * (-130357457281 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (16993066668767739912961 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G030082P05AtanDown * q11EdgeS002G030082P05AtanDown) = N3.frac (16993066668767739912961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G030082P05AtanDown ^ 2) = (q11EdgeS002G030082P05AtanDown * q11EdgeS002G030082P05AtanDown) := pow_two q11EdgeS002G030082P05AtanDown
  have hBridge10 : (q11EdgeS002G030082P05AtanDown ^ 2) = N3.frac (16993066668767739912961) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (16993066668767739912961 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (16993066668767739912961 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G030082P05AtanP0 * (q11EdgeS002G030082P05AtanDown ^ 2)) = N3.frac (16993066668767739912961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (16993066668767739912961 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (16993066668767739912961 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G030082P05AtanP0 * (q11EdgeS002G030082P05AtanDown ^ 2)) = q11EdgeS002G030082P05AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G030082P05AtanDown ^ 2) 0 q11EdgeS002G030082P05AtanP0 q11EdgeS002G030082P05AtanP1 q11EdgeS002G030082P05AtanP0_exact hBridge19
private theorem root158SharedFracBridge_427cfec2d5ec3bd4 : q11EdgeS002G030082P05AtanP2 = N3.frac (288764314809185133273851005141849363855787521) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS002G030082P05AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G030082P05AtanP2_exact : (q11EdgeS002G030082P05AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G030082P05AtanP2 := by
  have hBridge1 : q11EdgeS002G030082P05AtanP2 = N3.frac (288764314809185133273851005141849363855787521) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_427cfec2d5ec3bd4
  have hBridge2 : q11EdgeS002G030082P05AtanP1 = N3.frac (16993066668767739912961) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_3c86e6292e9a101e
  have hBridge3 : q11EdgeS002G030082P05AtanDown = N3.frac (-130357457281) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-130357457281 : Int) * (-130357457281 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (16993066668767739912961 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G030082P05AtanDown * q11EdgeS002G030082P05AtanDown) = N3.frac (16993066668767739912961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G030082P05AtanDown ^ 2) = (q11EdgeS002G030082P05AtanDown * q11EdgeS002G030082P05AtanDown) := pow_two q11EdgeS002G030082P05AtanDown
  have hBridge10 : (q11EdgeS002G030082P05AtanDown ^ 2) = N3.frac (16993066668767739912961) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (16993066668767739912961 : Int) * (16993066668767739912961 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (288764314809185133273851005141849363855787521 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G030082P05AtanP1 * (q11EdgeS002G030082P05AtanDown ^ 2)) = N3.frac (288764314809185133273851005141849363855787521) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (288764314809185133273851005141849363855787521 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (288764314809185133273851005141849363855787521 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G030082P05AtanP1 * (q11EdgeS002G030082P05AtanDown ^ 2)) = q11EdgeS002G030082P05AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G030082P05AtanDown ^ 2) 1 q11EdgeS002G030082P05AtanP1 q11EdgeS002G030082P05AtanP2 q11EdgeS002G030082P05AtanP1_exact hBridge19
private theorem root158SharedFracBridge_6ddb1ffe9719c9af : q11EdgeS002G030082P05AtanP3 = N3.frac (4906991253113518558394861829017258592479672676060665558728649959681) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS002G030082P05AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G030082P05AtanP3_exact : (q11EdgeS002G030082P05AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G030082P05AtanP3 := by
  have hBridge1 : q11EdgeS002G030082P05AtanP3 = N3.frac (4906991253113518558394861829017258592479672676060665558728649959681) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_6ddb1ffe9719c9af
  have hBridge2 : q11EdgeS002G030082P05AtanP2 = N3.frac (288764314809185133273851005141849363855787521) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_427cfec2d5ec3bd4
  have hBridge3 : q11EdgeS002G030082P05AtanDown = N3.frac (-130357457281) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-130357457281 : Int) * (-130357457281 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (16993066668767739912961 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G030082P05AtanDown * q11EdgeS002G030082P05AtanDown) = N3.frac (16993066668767739912961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G030082P05AtanDown ^ 2) = (q11EdgeS002G030082P05AtanDown * q11EdgeS002G030082P05AtanDown) := pow_two q11EdgeS002G030082P05AtanDown
  have hBridge10 : (q11EdgeS002G030082P05AtanDown ^ 2) = N3.frac (16993066668767739912961) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (288764314809185133273851005141849363855787521 : Int) * (16993066668767739912961 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (4906991253113518558394861829017258592479672676060665558728649959681 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G030082P05AtanP2 * (q11EdgeS002G030082P05AtanDown ^ 2)) = N3.frac (4906991253113518558394861829017258592479672676060665558728649959681) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4906991253113518558394861829017258592479672676060665558728649959681 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (4906991253113518558394861829017258592479672676060665558728649959681 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G030082P05AtanP2 * (q11EdgeS002G030082P05AtanDown ^ 2)) = q11EdgeS002G030082P05AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G030082P05AtanDown ^ 2) 2 q11EdgeS002G030082P05AtanP2 q11EdgeS002G030082P05AtanP3 q11EdgeS002G030082P05AtanP2_exact hBridge19
private theorem root158SharedFracBridge_577db2face4bcbe0 : q11EdgeS002G030082P05AtanP4 = N3.frac (83384829507218176472424899187413221601082252595074030721408003410908809166770527099325441) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS002G030082P05AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G030082P05AtanP4_exact : (q11EdgeS002G030082P05AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G030082P05AtanP4 := by
  have hBridge1 : q11EdgeS002G030082P05AtanP4 = N3.frac (83384829507218176472424899187413221601082252595074030721408003410908809166770527099325441) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_577db2face4bcbe0
  have hBridge2 : q11EdgeS002G030082P05AtanP3 = N3.frac (4906991253113518558394861829017258592479672676060665558728649959681) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_6ddb1ffe9719c9af
  have hBridge3 : q11EdgeS002G030082P05AtanDown = N3.frac (-130357457281) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-130357457281 : Int) * (-130357457281 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (16993066668767739912961 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G030082P05AtanDown * q11EdgeS002G030082P05AtanDown) = N3.frac (16993066668767739912961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G030082P05AtanDown ^ 2) = (q11EdgeS002G030082P05AtanDown * q11EdgeS002G030082P05AtanDown) := pow_two q11EdgeS002G030082P05AtanDown
  have hBridge10 : (q11EdgeS002G030082P05AtanDown ^ 2) = N3.frac (16993066668767739912961) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4906991253113518558394861829017258592479672676060665558728649959681 : Int) * (16993066668767739912961 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (83384829507218176472424899187413221601082252595074030721408003410908809166770527099325441 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G030082P05AtanP3 * (q11EdgeS002G030082P05AtanDown ^ 2)) = N3.frac (83384829507218176472424899187413221601082252595074030721408003410908809166770527099325441) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (83384829507218176472424899187413221601082252595074030721408003410908809166770527099325441 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (83384829507218176472424899187413221601082252595074030721408003410908809166770527099325441 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G030082P05AtanP3 * (q11EdgeS002G030082P05AtanDown ^ 2)) = q11EdgeS002G030082P05AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G030082P05AtanDown ^ 2) 3 q11EdgeS002G030082P05AtanP3 q11EdgeS002G030082P05AtanP4 q11EdgeS002G030082P05AtanP3_exact hBridge19
private theorem root158SharedFracBridge_0207913c0c646d98 : q11EdgeS002G030082P05AtanP5 = N3.frac (1416963966979989921765444882841068531250602245678464506115110289513750013217481017523942440150196793875152940801) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS002G030082P05AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G030082P05AtanP5_exact : (q11EdgeS002G030082P05AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G030082P05AtanP5 := by
  have hBridge1 : q11EdgeS002G030082P05AtanP5 = N3.frac (1416963966979989921765444882841068531250602245678464506115110289513750013217481017523942440150196793875152940801) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_0207913c0c646d98
  have hBridge2 : q11EdgeS002G030082P05AtanP4 = N3.frac (83384829507218176472424899187413221601082252595074030721408003410908809166770527099325441) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_577db2face4bcbe0
  have hBridge3 : q11EdgeS002G030082P05AtanDown = N3.frac (-130357457281) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-130357457281 : Int) * (-130357457281 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (16993066668767739912961 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G030082P05AtanDown * q11EdgeS002G030082P05AtanDown) = N3.frac (16993066668767739912961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G030082P05AtanDown ^ 2) = (q11EdgeS002G030082P05AtanDown * q11EdgeS002G030082P05AtanDown) := pow_two q11EdgeS002G030082P05AtanDown
  have hBridge10 : (q11EdgeS002G030082P05AtanDown ^ 2) = N3.frac (16993066668767739912961) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (83384829507218176472424899187413221601082252595074030721408003410908809166770527099325441 : Int) * (16993066668767739912961 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (1416963966979989921765444882841068531250602245678464506115110289513750013217481017523942440150196793875152940801 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G030082P05AtanP4 * (q11EdgeS002G030082P05AtanDown ^ 2)) = N3.frac (1416963966979989921765444882841068531250602245678464506115110289513750013217481017523942440150196793875152940801) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1416963966979989921765444882841068531250602245678464506115110289513750013217481017523942440150196793875152940801 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (1416963966979989921765444882841068531250602245678464506115110289513750013217481017523942440150196793875152940801 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G030082P05AtanP4 * (q11EdgeS002G030082P05AtanDown ^ 2)) = q11EdgeS002G030082P05AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G030082P05AtanDown ^ 2) 4 q11EdgeS002G030082P05AtanP4 q11EdgeS002G030082P05AtanP5 q11EdgeS002G030082P05AtanP4_exact hBridge19
private theorem root158SharedFracBridge_ed88b23e98356347 : q11EdgeS002G030082P05AtanP6 = N3.frac (24078563158132579155206399893362586653708170172543235720861778310196877903208738059969131647624395336374814030024381497739122925621761) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS002G030082P05AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G030082P05AtanP6_exact : (q11EdgeS002G030082P05AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G030082P05AtanP6 := by
  have hBridge1 : q11EdgeS002G030082P05AtanP6 = N3.frac (24078563158132579155206399893362586653708170172543235720861778310196877903208738059969131647624395336374814030024381497739122925621761) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_ed88b23e98356347
  have hBridge2 : q11EdgeS002G030082P05AtanP5 = N3.frac (1416963966979989921765444882841068531250602245678464506115110289513750013217481017523942440150196793875152940801) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_0207913c0c646d98
  have hBridge3 : q11EdgeS002G030082P05AtanDown = N3.frac (-130357457281) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-130357457281 : Int) * (-130357457281 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (16993066668767739912961 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G030082P05AtanDown * q11EdgeS002G030082P05AtanDown) = N3.frac (16993066668767739912961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G030082P05AtanDown ^ 2) = (q11EdgeS002G030082P05AtanDown * q11EdgeS002G030082P05AtanDown) := pow_two q11EdgeS002G030082P05AtanDown
  have hBridge10 : (q11EdgeS002G030082P05AtanDown ^ 2) = N3.frac (16993066668767739912961) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1416963966979989921765444882841068531250602245678464506115110289513750013217481017523942440150196793875152940801 : Int) * (16993066668767739912961 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (24078563158132579155206399893362586653708170172543235720861778310196877903208738059969131647624395336374814030024381497739122925621761 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G030082P05AtanP5 * (q11EdgeS002G030082P05AtanDown ^ 2)) = N3.frac (24078563158132579155206399893362586653708170172543235720861778310196877903208738059969131647624395336374814030024381497739122925621761) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (24078563158132579155206399893362586653708170172543235720861778310196877903208738059969131647624395336374814030024381497739122925621761 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (24078563158132579155206399893362586653708170172543235720861778310196877903208738059969131647624395336374814030024381497739122925621761 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G030082P05AtanP5 * (q11EdgeS002G030082P05AtanDown ^ 2)) = q11EdgeS002G030082P05AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G030082P05AtanDown ^ 2) 5 q11EdgeS002G030082P05AtanP5 q11EdgeS002G030082P05AtanP6 q11EdgeS002G030082P05AtanP5_exact hBridge19
def q11EdgeS002G030082P05AtanSeries : QI := ⟨((-18245586004654503357953406588448447142691846893996319245746086594738877375420166923055399842821402390007798231560961393664840789001867938482390430467894426021129 : Rat) / (45045 * 2 ^ 520)), ((-18245586004492132170045283010410596051929954580481953487322532645328644925303262182665951456406448271473411570256916086916387093929556261029943004758316646585079 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS002G030082P05AtanShifted : QI := ⟨((1872172770370467413117044331783968330839751916718403798026772381584139744973341406389507459302759371535294526806575529410784019554201699624799810660133701461653780146040003399 : Rat) / (4295825958251953125 * 2 ^ 520)), ((1872172770385952336309769359692144219413708600354972546109453623812188798383211396443491260106048931414811830303664965672667374448738760620162052944815499982370199089862223033 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS002G030082P05AtanPositive : QI := ⟨((21289200208074544593663199268173254237515724213576954011778328702860428355801490256165114687593838420071864995694188128737561841010993334786941719033799444161114720642283789127 : Rat) / (4295825958251953125 * 2 ^ 520)), ((21289200208090029516929649236047770981357052962160322361766809265570482335932497676057043661826652262613740749845687741378876041248793367481609056979035946446874731348737729721 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS002G030082P05AtanValue : QI := ⟨((1587503712143 : Rat) / 1099511627776), ((1587503712145 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_e52e7c8fb0f73e35 : q11EdgeS002G030082P05AtanSeries.lo = N3.frac (-18245586004654503357953406588448447142691846893996319245746086594738877375420166923055399842821402390007798231560961393664840789001867938482390430467894426021129) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G030082P05AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_328ecd8eb064fc0c : q11EdgeS002G030082P05AtanSeries.hi = N3.frac (-18245586004492132170045283010410596051929954580481953487322532645328644925303262182665951456406448271473411570256916086916387093929556261029943004758316646585079) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G030082P05AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G030082P05AtanSeries_exact : atser q11EdgeS002G030082P05AtanRatio = q11EdgeS002G030082P05AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G030082P05AtanRatio q11EdgeS002G030082P05AtanDown q11EdgeS002G030082P05AtanUp q11EdgeS002G030082P05AtanH0 q11EdgeS002G030082P05AtanP6 q11EdgeS002G030082P05AtanSeries
    q11EdgeS002G030082P05AtanDown_exact q11EdgeS002G030082P05AtanUp_exact q11EdgeS002G030082P05AtanH0_exact q11EdgeS002G030082P05AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G030082P05AtanDown = N3.frac (-130357457281) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G030082P05AtanUp = N3.frac (-1018417635) (8589934592) := rfl
  have hBridge6 : q11EdgeS002G030082P05AtanH0 = N3.frac (8905922885784578424928154125185300205029737281899304687417425691020508684989260580573796368210273536642255180679961849539013) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_d88bd334756c8e49
  have hBridge7 : q11EdgeS002G030082P05AtanP6 = N3.frac (24078563158132579155206399893362586653708170172543235720861778310196877903208738059969131647624395336374814030024381497739122925621761) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_ed88b23e98356347
  have hInt8 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-130357457281 : Int) * 1 < (0 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 130357457280 rfl
  have hBridge11 : q11EdgeS002G030082P05AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (-130357457281 : Int) * (8905922885784578424928154125185300205029737281899304687417425691020508684989260580573796368210273536642255180679961849539013 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (-1160953462131543424196166116868026697686324519059841665333620127732197866198377022075925918536963678978167567894989063333991636690403653 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G030082P05AtanDown * q11EdgeS002G030082P05AtanH0) = N3.frac (-1160953462131543424196166116868026697686324519059841665333620127732197866198377022075925918536963678978167567894989063333991636690403653) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS002G030082P05AtanDown) = N3.frac (130357457281) (1099511627776) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-130357457281) (1099511627776))
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (130357457281 : Int) * (24078563158132579155206399893362586653708170172543235720861778310196877903208738059969131647624395336374814030024381497739122925621761 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (3138820268274128134959169342836816345154423533507983249607752506577181877967105924478344894933862260194935445323222762479974514859146449921491841 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS002G030082P05AtanDown) * q11EdgeS002G030082P05AtanP6) = N3.frac (3138820268274128134959169342836816345154423533507983249607752506577181877967105924478344894933862260194935445323222762479974514859146449921491841) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (3138820268274128134959169342836816345154423533507983249607752506577181877967105924478344894933862260194935445323222762479974514859146449921491841 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (3138820268274128134959169342836816345154423533507983249607752506577181877967105924478344894933862260194935445323222762479974514859146449921491841 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS002G030082P05AtanDown) * q11EdgeS002G030082P05AtanP6) / (13 : Rat)) = N3.frac (3138820268274128134959169342836816345154423533507983249607752506577181877967105924478344894933862260194935445323222762479974514859146449921491841) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt33 : ((-1160953462131543424196166116868026697686324519059841665333620127732197866198377022075925918536963678978167567894989063333991636690403653 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (3138820268274128134959169342836816345154423533507983249607752506577181877967105924478344894933862260194935445323222762479974514859146449921491841 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (-18245586004654503357953406588448447142691846893996319245746086594738877375420166923055399842821402390007798231560961393664840789001867938482390430467894426021129 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS002G030082P05AtanDown * q11EdgeS002G030082P05AtanH0) - (((-q11EdgeS002G030082P05AtanDown) * q11EdgeS002G030082P05AtanP6) / (13 : Rat))) = N3.frac (-18245586004654503357953406588448447142691846893996319245746086594738877375420166923055399842821402390007798231560961393664840789001867938482390430467894426021129) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt36 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt38 : ((-1160953462131543424196166116868026697686324519059841665333620127732197866198377022075925918536963678978167567894989063333991636690403653 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (3138820268274128134959169342836816345154423533507983249607752506577181877967105924478344894933862260194935445323222762479974514859146449921491841 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (-18245586004632751333494266880473180099145987756724399090658876270819095650549587052641087798764767459885906566097810491028750855257881715094416545569938487562999 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS002G030082P05AtanDown * q11EdgeS002G030082P05AtanH0) + (((-q11EdgeS002G030082P05AtanDown) * q11EdgeS002G030082P05AtanP6) / (13 : Rat))) = N3.frac (-18245586004632751333494266880473180099145987756724399090658876270819095650549587052641087798764767459885906566097810491028750855257881715094416545569938487562999) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-1018417635 : Int) * 1099511627776 - (-130357457281 : Int) * 8589934592) * (1099511627776 : Int) = (1 : Int) * 8589934592 * 1099511627776 := rfl
  have hBridge44 : (q11EdgeS002G030082P05AtanUp - q11EdgeS002G030082P05AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt48 : ((-18245586004632751333494266880473180099145987756724399090658876270819095650549587052641087798764767459885906566097810491028750855257881715094416545569938487562999 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (-18245586004492132170045283010410596051929954580481953487322532645328644925303262182665951456406448271473411570256916086916387093929556261029943004758316646585079 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS002G030082P05AtanDown * q11EdgeS002G030082P05AtanH0) + (((-q11EdgeS002G030082P05AtanDown) * q11EdgeS002G030082P05AtanP6) / (13 : Rat))) + (q11EdgeS002G030082P05AtanUp - q11EdgeS002G030082P05AtanDown)) = N3.frac (-18245586004492132170045283010410596051929954580481953487322532645328644925303262182665951456406448271473411570256916086916387093929556261029943004758316646585079) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS002G030082P05AtanSeries.lo = N3.frac (-18245586004654503357953406588448447142691846893996319245746086594738877375420166923055399842821402390007798231560961393664840789001867938482390430467894426021129) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e52e7c8fb0f73e35
  have hBridge53 : q11EdgeS002G030082P05AtanSeries.hi = N3.frac (-18245586004492132170045283010410596051929954580481953487322532645328644925303262182665951456406448271473411570256916086916387093929556261029943004758316646585079) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_328ecd8eb064fc0c
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt56 : (-18245586004654503357953406588448447142691846893996319245746086594738877375420166923055399842821402390007798231560961393664840789001867938482390430467894426021129 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (-18245586004654503357953406588448447142691846893996319245746086594738877375420166923055399842821402390007798231560961393664840789001867938482390430467894426021129 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS002G030082P05AtanDown * q11EdgeS002G030082P05AtanH0) - (((-q11EdgeS002G030082P05AtanDown) * q11EdgeS002G030082P05AtanP6) / (13 : Rat))) = q11EdgeS002G030082P05AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt60 : (-18245586004492132170045283010410596051929954580481953487322532645328644925303262182665951456406448271473411570256916086916387093929556261029943004758316646585079 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (-18245586004492132170045283010410596051929954580481953487322532645328644925303262182665951456406448271473411570256916086916387093929556261029943004758316646585079 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS002G030082P05AtanDown * q11EdgeS002G030082P05AtanH0) + (((-q11EdgeS002G030082P05AtanDown) * q11EdgeS002G030082P05AtanP6) / (13 : Rat))) + (q11EdgeS002G030082P05AtanUp - q11EdgeS002G030082P05AtanDown)) = q11EdgeS002G030082P05AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_578c935f12ad5635 : q11EdgeS002G030082P05AtanShifted.lo = N3.frac (1872172770370467413117044331783968330839751916718403798026772381584139744973341406389507459302759371535294526806575529410784019554201699624799810660133701461653780146040003399) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G030082P05AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_baf9f04c6edc07ee : q11EdgeS002G030082P05AtanShifted.hi = N3.frac (1872172770385952336309769359692144219413708600354972546109453623812188798383211396443491260106048931414811830303664965672667374448738760620162052944815499982370199089862223033) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G030082P05AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G030082P05AtanShifted_exact : atanS q11EdgeS002G030082P05AtanReduced = q11EdgeS002G030082P05AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G030082P05AtanReduced q11EdgeS002G030082P05AtanRatio q11EdgeS002G030082P05AtanIndex q11EdgeS002G030082P05AtanSeries q11EdgeS002G030082P05AtanShifted
    q11EdgeS002G030082P05AtanIndex_exact q11EdgeS002G030082P05AtanRatio_exact q11EdgeS002G030082P05AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS002G030082P05AtanSeries.lo = N3.frac (-18245586004654503357953406588448447142691846893996319245746086594738877375420166923055399842821402390007798231560961393664840789001867938482390430467894426021129) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e52e7c8fb0f73e35
  have hBridge9 : q11EdgeS002G030082P05AtanSeries.hi = N3.frac (-18245586004492132170045283010410596051929954580481953487322532645328644925303262182665951456406448271473411570256916086916387093929556261029943004758316646585079) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_328ecd8eb064fc0c
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((244978663126864154172 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (-18245586004654503357953406588448447142691846893996319245746086594738877375420166923055399842821402390007798231560961393664840789001867938482390430467894426021129 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (1872172770370467413117044331783968330839751916718403798026772381584139744973341406389507459302759371535294526806575529410784019554201699624799810660133701461653780146040003399 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS002G030082P05AtanSeries.lo) = N3.frac (1872172770370467413117044331783968330839751916718403798026772381584139744973341406389507459302759371535294526806575529410784019554201699624799810660133701461653780146040003399) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((244978663126864154174 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (-18245586004492132170045283010410596051929954580481953487322532645328644925303262182665951456406448271473411570256916086916387093929556261029943004758316646585079 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (1872172770385952336309769359692144219413708600354972546109453623812188798383211396443491260106048931414811830303664965672667374448738760620162052944815499982370199089862223033 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS002G030082P05AtanSeries.hi) = N3.frac (1872172770385952336309769359692144219413708600354972546109453623812188798383211396443491260106048931414811830303664965672667374448738760620162052944815499982370199089862223033) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS002G030082P05AtanShifted.lo = N3.frac (1872172770370467413117044331783968330839751916718403798026772381584139744973341406389507459302759371535294526806575529410784019554201699624799810660133701461653780146040003399) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_578c935f12ad5635
  have hBridge21 : q11EdgeS002G030082P05AtanShifted.hi = N3.frac (1872172770385952336309769359692144219413708600354972546109453623812188798383211396443491260106048931414811830303664965672667374448738760620162052944815499982370199089862223033) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_baf9f04c6edc07ee
  have hInt22 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (1872172770370467413117044331783968330839751916718403798026772381584139744973341406389507459302759371535294526806575529410784019554201699624799810660133701461653780146040003399 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (1872172770370467413117044331783968330839751916718403798026772381584139744973341406389507459302759371535294526806575529410784019554201699624799810660133701461653780146040003399 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS002G030082P05AtanSeries.lo) = q11EdgeS002G030082P05AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt27 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt28 : (1872172770385952336309769359692144219413708600354972546109453623812188798383211396443491260106048931414811830303664965672667374448738760620162052944815499982370199089862223033 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (1872172770385952336309769359692144219413708600354972546109453623812188798383211396443491260106048931414811830303664965672667374448738760620162052944815499982370199089862223033 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS002G030082P05AtanSeries.hi) = q11EdgeS002G030082P05AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS002G030082P05AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_dd81afbf9dbe3d86 : q11EdgeS002G030082P05AtanPositive.lo = N3.frac (21289200208074544593663199268173254237515724213576954011778328702860428355801490256165114687593838420071864995694188128737561841010993334786941719033799444161114720642283789127) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G030082P05AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_f15a1b65d1c966fb : q11EdgeS002G030082P05AtanPositive.hi = N3.frac (21289200208090029516929649236047770981357052962160322361766809265570482335932497676057043661826652262613740749845687741378876041248793367481609056979035946446874731348737729721) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G030082P05AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G030082P05AtanPositive_exact : atanP q11EdgeS002G030082P05AtanMagnitude = q11EdgeS002G030082P05AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G030082P05AtanMagnitude q11EdgeS002G030082P05AtanReduced q11EdgeS002G030082P05AtanShifted q11EdgeS002G030082P05AtanPositive
    q11EdgeS002G030082P05AtanReduced_exact q11EdgeS002G030082P05AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G030082P05AtanMagnitude = N3.frac (238125094620201048853) (30398300143750000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (30398300143750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 30398300143749999999 rfl
  have hInt7 : (1 : Int) * 30398300143750000000 < (238125094620201048853 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 207726794476451048852 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G030082P05AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G030082P05AtanShifted.lo = N3.frac (1872172770370467413117044331783968330839751916718403798026772381584139744973341406389507459302759371535294526806575529410784019554201699624799810660133701461653780146040003399) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_578c935f12ad5635
  have hBridge24 : q11EdgeS002G030082P05AtanShifted.hi = N3.frac (1872172770385952336309769359692144219413708600354972546109453623812188798383211396443491260106048931414811830303664965672667374448738760620162052944815499982370199089862223033) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_baf9f04c6edc07ee
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt32 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt33 : ((157079632679489661923 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) - (1872172770385952336309769359692144219413708600354972546109453623812188798383211396443491260106048931414811830303664965672667374448738760620162052944815499982370199089862223033 : Int) * 100000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (21289200208074544593663199268173254237515724213576954011778328702860428355801490256165114687593838420071864995694188128737561841010993334786941719033799444161114720642283789127 : Int) * 100000000000000000000 * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G030082P05AtanShifted.hi) = N3.frac (21289200208074544593663199268173254237515724213576954011778328702860428355801490256165114687593838420071864995694188128737561841010993334786941719033799444161114720642283789127) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) - (1872172770370467413117044331783968330839751916718403798026772381584139744973341406389507459302759371535294526806575529410784019554201699624799810660133701461653780146040003399 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (21289200208090029516929649236047770981357052962160322361766809265570482335932497676057043661826652262613740749845687741378876041248793367481609056979035946446874731348737729721 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G030082P05AtanShifted.lo) = N3.frac (21289200208090029516929649236047770981357052962160322361766809265570482335932497676057043661826652262613740749845687741378876041248793367481609056979035946446874731348737729721) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G030082P05AtanPositive.lo = N3.frac (21289200208074544593663199268173254237515724213576954011778328702860428355801490256165114687593838420071864995694188128737561841010993334786941719033799444161114720642283789127) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_dd81afbf9dbe3d86
  have hBridge46 : q11EdgeS002G030082P05AtanPositive.hi = N3.frac (21289200208090029516929649236047770981357052962160322361766809265570482335932497676057043661826652262613740749845687741378876041248793367481609056979035946446874731348737729721) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f15a1b65d1c966fb
  have hInt47 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt48 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt49 : (21289200208074544593663199268173254237515724213576954011778328702860428355801490256165114687593838420071864995694188128737561841010993334786941719033799444161114720642283789127 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (21289200208074544593663199268173254237515724213576954011778328702860428355801490256165114687593838420071864995694188128737561841010993334786941719033799444161114720642283789127 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G030082P05AtanShifted.hi) = q11EdgeS002G030082P05AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (21289200208090029516929649236047770981357052962160322361766809265570482335932497676057043661826652262613740749845687741378876041248793367481609056979035946446874731348737729721 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (21289200208090029516929649236047770981357052962160322361766809265570482335932497676057043661826652262613740749845687741378876041248793367481609056979035946446874731348737729721 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G030082P05AtanShifted.lo) = q11EdgeS002G030082P05AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G030082P05AtanValue_exact : atanI q11EdgeS002G030082P05AtanArgument = q11EdgeS002G030082P05AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G030082P05AtanArgument q11EdgeS002G030082P05AtanMagnitude q11EdgeS002G030082P05AtanPositive q11EdgeS002G030082P05AtanValue
    q11EdgeS002G030082P05AtanMagnitude_exact q11EdgeS002G030082P05AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G030082P05AtanArgument = N3.frac (238125094620201048853) (30398300143750000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (30398300143750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 30398300143749999999 rfl
  have hInt7 : (0 : Int) * 30398300143750000000 ≤ (238125094620201048853 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 238125094620201048853 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G030082P05AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G030082P05AtanPositive.lo = N3.frac (21289200208074544593663199268173254237515724213576954011778328702860428355801490256165114687593838420071864995694188128737561841010993334786941719033799444161114720642283789127) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_dd81afbf9dbe3d86
  have hBridge10 : q11EdgeS002G030082P05AtanPositive.hi = N3.frac (21289200208090029516929649236047770981357052962160322361766809265570482335932497676057043661826652262613740749845687741378876041248793367481609056979035946446874731348737729721) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f15a1b65d1c966fb
  have hInt11 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt12 : (1587503712143 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) ≤ (21289200208074544593663199268173254237515724213576954011778328702860428355801490256165114687593838420071864995694188128737561841010993334786941719033799444161114720642283789127 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 12014583049595143780295550083795923507543544726211018362817461087978060472057367749578470700775821918533490754133636794198017936996734965353761810603341840072957197164899991552 rfl
  have hInt13 : (21289200208074544593663199268173254237515724213576954011778328702860428355801490256165114687593838420071864995694188128737561841010993334786941719033799444161114720642283789127 : Int) * 1099511627776 < ((1587503712143 : Int)+1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 2730404943673027273178862905563996873616319370189966981410024879610974213847488782893219430106213357352678314518957545663001195114205787654956541923002351927042802835100008447 rfl
  have hBridge14 : (rdn q11EdgeS002G030082P05AtanPositive.lo) = N3.frac (1587503712143) 1099511627776 := root129_rdn_cert (1587503712143 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((1587503712145 : Int)-1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) < (21289200208090029516929649236047770981357052962160322361766809265570482335932497676057043661826652262613740749845687741378876041248793367481609056979035946446874731348737729721 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 14295448243007831873393949024782598544028069166643567372857872735060555762261259680405889375896954534110250492165885585664119038185498551332721231585731725213317128443444330495 rfl
  have hInt17 : (21289200208090029516929649236047770981357052962160322361766809265570482335932497676057043661826652262613740749845687741378876041248793367481609056979035946446874731348737729721 : Int) * 1099511627776 ≤ (1587503712145 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 449539750260339180080463964577321837131794929757417971369613232528478923643596852065800754985080741775918576486708754196900093925442201675997120940612466786682871556555669504 rfl
  have hBridge18 : (rup q11EdgeS002G030082P05AtanPositive.hi) = N3.frac (1587503712145) 1099511627776 := root129_rup_cert (1587503712145 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G030082P05AtanValue.lo = N3.frac (1587503712143) (1099511627776) := rfl
  have hBridge20 : q11EdgeS002G030082P05AtanValue.hi = N3.frac (1587503712145) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1587503712143 : Int) * 1099511627776 = (1587503712143 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G030082P05AtanPositive.lo) = q11EdgeS002G030082P05AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1587503712145 : Int) * 1099511627776 = (1587503712145 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G030082P05AtanPositive.hi) = q11EdgeS002G030082P05AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G030082P05 : EV := ⟨⟨((-40910788885 : Rat) / 68719476736), ((-654572622157 : Rat) / 1099511627776)⟩, ⟨((464246486311 : Rat) / 1099511627776), ((58030810789 : Rat) / 137438953472)⟩, ⟨((1587503712143 : Rat) / 1099511627776), ((1587503712145 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS002G030082P05AtU_exact : edge q11EdgeS002G030082P05U q11EdgeS002G030082Y = q11EdgeS002G030082P05 := by
  refine q11Edge082_exact q11EdgeS002G030082P05U q11EdgeS002G030082Y q11EdgeS002G030082P05LogArgument q11EdgeS002G030082P05AtanArgument q11EdgeS002G030082P05LogValue q11EdgeS002G030082P05AtanValue q11EdgeS002G030082P05
    q11EdgeS002G030082P05LogArgument_exact q11EdgeS002G030082P05AtanArgument_exact q11EdgeS002G030082P05LogValue_exact q11EdgeS002G030082P05AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G030082P05U = N3.frac (238125094620201048853) (157377736421965422500) := rfl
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
  have hInt18 : (0 : Int) * 157377736421965422500 ≤ (238125094620201048853 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 238125094620201048853 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G030082P05U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (62951094568786169 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 62951094568786168 rfl
  have hInt22 : (0 : Int) * 62951094568786169 ≤ (12159320057500000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12159320057500000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G030082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G030082P05LogValue.lo = N3.frac (464246486311) (549755813888) := rfl
  have hBridge25 : q11EdgeS002G030082P05LogValue.hi = N3.frac (58030810789) (68719476736) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (464246486311 : Int) * (1099511627776 : Int) = (464246486311 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G030082P05LogValue.lo) = N3.frac (464246486311) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (58030810789 : Int) * (137438953472 : Int) = (58030810789 : Int) * 2 * 68719476736 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G030082P05LogValue.hi) = N3.frac (58030810789) (137438953472) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G030082P05AtanValue.lo = N3.frac (1587503712143) (1099511627776) := rfl
  have hBridge37 : q11EdgeS002G030082P05AtanValue.hi = N3.frac (1587503712145) (1099511627776) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((464246486311 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-635265141465 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G030082P05LogValue.lo) - (1 : Rat)) = N3.frac (-635265141465) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (157377736421965422500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (34607730229803496738832515072000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (238125094620201048853 : Int) * (-635265141465 : Int) * (34607730229803496738832515072000 : Int) = (-30254514384053705949268484197929 : Int) * 157377736421965422500 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS002G030082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G030082P05LogValue.lo) - (1 : Rat))) = N3.frac (-30254514384053705949268484197929) (34607730229803496738832515072000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (62951094568786169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (2162983139362718546177032192 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (12159320057500000 : Int) * (1587503712143 : Int) * (2162983139362718546177032192 : Int) = (603217679013002694006953125 : Int) * 62951094568786169 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS002G030082Y * q11EdgeS002G030082P05AtanValue.lo) = N3.frac (603217679013002694006953125) (2162983139362718546177032192) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (34607730229803496738832515072000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2162983139362718546177032192 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (34607730229803496738832515072000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-30254514384053705949268484197929 : Int) * 2162983139362718546177032192 + (603217679013002694006953125 : Int) * 34607730229803496738832515072000) * (34607730229803496738832515072000 : Int) = (-20603031519845662845157234197929 : Int) * 34607730229803496738832515072000 * 2162983139362718546177032192 := rfl
  have hBridge57 : ((q11EdgeS002G030082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G030082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS002G030082Y * q11EdgeS002G030082P05AtanValue.lo)) = N3.frac (-20603031519845662845157234197929) (34607730229803496738832515072000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((58030810789 : Int) * 1 - (1 : Int) * 137438953472) * (137438953472 : Int) = (-79408142683 : Int) * 137438953472 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G030082P05LogValue.hi) - (1 : Rat)) = N3.frac (-79408142683) (137438953472) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (157377736421965422500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (21629831393627185461770321920000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (238125094620201048853 : Int) * (-79408142683 : Int) * (21629831393627185461770321920000 : Int) = (-18909071490003800581465277492599 : Int) * 157377736421965422500 * 137438953472 := rfl
  have hBridge67 : (q11EdgeS002G030082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G030082P05LogValue.hi) - (1 : Rat))) = N3.frac (-18909071490003800581465277492599) (21629831393627185461770321920000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (62951094568786169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (2162983139362718546177032192 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (12159320057500000 : Int) * (1587503712145 : Int) * (2162983139362718546177032192 : Int) = (603217679013762651510546875 : Int) * 62951094568786169 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS002G030082Y * q11EdgeS002G030082P05AtanValue.hi) = N3.frac (603217679013762651510546875) (2162983139362718546177032192) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (21629831393627185461770321920000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (2162983139362718546177032192 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (21629831393627185461770321920000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-18909071490003800581465277492599 : Int) * 2162983139362718546177032192 + (603217679013762651510546875 : Int) * 21629831393627185461770321920000) * (21629831393627185461770321920000 : Int) = (-12876894699866174066359808742599 : Int) * 21629831393627185461770321920000 * 2162983139362718546177032192 := rfl
  have hBridge77 : ((q11EdgeS002G030082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G030082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS002G030082Y * q11EdgeS002G030082P05AtanValue.hi)) = N3.frac (-12876894699866174066359808742599) (21629831393627185461770321920000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (34607730229803496738832515072000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-654572622160 : Int) * 34607730229803496738832515072000 ≤ (-20603031519845662845157234197929 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 22634238702094076119792637444096 rfl
  have hInt80 : (-20603031519845662845157234197929 : Int) * 1099511627776 < ((-654572622160 : Int)+1) * 34607730229803496738832515072000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11973491527709420619039877627903 rfl
  have hBridge81 : (rdn ((q11EdgeS002G030082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G030082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS002G030082Y * q11EdgeS002G030082P05AtanValue.lo))) = N3.frac (-654572622160) 1099511627776 := root129_rdn_cert (-654572622160 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (21629831393627185461770321920000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-654572622157 : Int)-1) * 21629831393627185461770321920000 < (-12876894699866174066359808742599 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11970221319745330439122820530175 rfl
  have hInt84 : (-12876894699866174066359808742599 : Int) * 1099511627776 ≤ (-654572622157 : Int) * 21629831393627185461770321920000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9659610073881855022647501389824 rfl
  have hBridge85 : (rup ((q11EdgeS002G030082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G030082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS002G030082Y * q11EdgeS002G030082P05AtanValue.hi))) = N3.frac (-654572622157) 1099511627776 := root129_rup_cert (-654572622157 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G030082P05.g.lo = N3.frac (-40910788885) (68719476736) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-654572622160 : Int) * 68719476736 = (-40910788885 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G030082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G030082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS002G030082Y * q11EdgeS002G030082P05AtanValue.lo))) = q11EdgeS002G030082P05.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G030082P05.g.hi = N3.frac (-654572622157) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-654572622157 : Int) * 1099511627776 = (-654572622157 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G030082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G030082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS002G030082Y * q11EdgeS002G030082P05AtanValue.hi))) = q11EdgeS002G030082P05.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G030082P05.l.lo = N3.frac (464246486311) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (464246486311 : Int) * 1099511627776 = (464246486311 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G030082P05LogValue.lo) = q11EdgeS002G030082P05.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G030082P05.l.hi = N3.frac (58030810789) (137438953472) := rfl
  have hInt102 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (58030810789 : Int) * 137438953472 = (58030810789 : Int) * 137438953472 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G030082P05LogValue.hi) = q11EdgeS002G030082P05.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G030082P05.a.lo = N3.frac (1587503712143) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1587503712143 : Int) * 1099511627776 = (1587503712143 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS002G030082P05AtanValue.lo = q11EdgeS002G030082P05.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G030082P05.a.hi = N3.frac (1587503712145) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1587503712145 : Int) * 1099511627776 = (1587503712145 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS002G030082P05AtanValue.hi = q11EdgeS002G030082P05.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G030082P05_exact : edge (q11EdgeS002G030082X - pinnedEdge 5) q11EdgeS002G030082Y = q11EdgeS002G030082P05 := by
  rw [q11EdgeS002G030082P05U_exact]
  exact q11EdgeS002G030082P05AtU_exact

end Li2Lean.P0.Q11Data
end
