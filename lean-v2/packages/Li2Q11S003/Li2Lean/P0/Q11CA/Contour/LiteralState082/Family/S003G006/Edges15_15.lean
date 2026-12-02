/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S003G006.Coordinates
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
def q11EdgeS003G006082E2U : Rat := ((1930154623495619796929 : Rat) / 5047365536463761605000)
def q11EdgeS003G006082E2LogArgument : Rat := ((4967444919449578977733800088641943197831041 : Rat) / 25475898858682115980209165386272176025000000)
def q11EdgeS003G006082E2AtanArgument : Rat := ((1930154623495619796929 : Rat) / 1114427229050000000000)
theorem q11EdgeS003G006082E2U_exact : q11EdgeS003G006082X - 2 = q11EdgeS003G006082E2U := by
  have hBridge1 : q11EdgeS003G006082X = N3.frac (12024885696423143006929) (5047365536463761605000) := rfl
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt3 : (5047365536463761605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5047365536463761605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12024885696423143006929 : Int) * 1 - (2 : Int) * 5047365536463761605000) * (5047365536463761605000 : Int) = (1930154623495619796929 : Int) * 5047365536463761605000 * 1 := rfl
  have hBridge7 : (q11EdgeS003G006082X - (2 : Rat)) = N3.frac (1930154623495619796929) (5047365536463761605000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS003G006082E2U = N3.frac (1930154623495619796929) (5047365536463761605000) := rfl
  have hInt9 : (5047365536463761605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5047365536463761605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1930154623495619796929 : Int) * 5047365536463761605000 = (1930154623495619796929 : Int) * 5047365536463761605000 := rfl
  have hBridge12 : (q11EdgeS003G006082X - (2 : Rat)) = q11EdgeS003G006082E2U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS003G006082E2LogArgument_exact : q11EdgeS003G006082E2U ^ 2 + q11EdgeS003G006082Y ^ 2 = q11EdgeS003G006082E2LogArgument := by
  have hBridge1 : q11EdgeS003G006082E2U = N3.frac (1930154623495619796929) (5047365536463761605000) := rfl
  have hInt2 : (5047365536463761605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5047365536463761605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25475898858682115980209165386272176025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1930154623495619796929 : Int) * (1930154623495619796929 : Int) * (25475898858682115980209165386272176025000000 : Int) = (3725496870601517813831300088641943197831041 : Int) * 5047365536463761605000 * 5047365536463761605000 := rfl
  have hBridge6 : (q11EdgeS003G006082E2U * q11EdgeS003G006082E2U) = N3.frac (3725496870601517813831300088641943197831041) (25475898858682115980209165386272176025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G006082E2U ^ 2) = (q11EdgeS003G006082E2U * q11EdgeS003G006082E2U) := pow_two q11EdgeS003G006082E2U
  have hBridge8 : (q11EdgeS003G006082E2U ^ 2) = N3.frac (3725496870601517813831300088641943197831041) (25475898858682115980209165386272176025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G006082Y = N3.frac (222885445810000000) (1009473107292752321) := rfl
  have hInt10 : (1009473107292752321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1009473107292752321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1019035954347284639208366615450887041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (222885445810000000 : Int) * (222885445810000000 : Int) * (1019035954347284639208366615450887041 : Int) = (49677921953922446556100000000000000 : Int) * 1009473107292752321 * 1009473107292752321 := rfl
  have hBridge14 : (q11EdgeS003G006082Y * q11EdgeS003G006082Y) = N3.frac (49677921953922446556100000000000000) (1019035954347284639208366615450887041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS003G006082Y ^ 2) = (q11EdgeS003G006082Y * q11EdgeS003G006082Y) := pow_two q11EdgeS003G006082Y
  have hBridge16 : (q11EdgeS003G006082Y ^ 2) = N3.frac (49677921953922446556100000000000000) (1019035954347284639208366615450887041) := hBridge15.trans hBridge14
  have hInt17 : (25475898858682115980209165386272176025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1019035954347284639208366615450887041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (25475898858682115980209165386272176025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((3725496870601517813831300088641943197831041 : Int) * 1019035954347284639208366615450887041 + (49677921953922446556100000000000000 : Int) * 25475898858682115980209165386272176025000000) * (25475898858682115980209165386272176025000000 : Int) = (4967444919449578977733800088641943197831041 : Int) * 25475898858682115980209165386272176025000000 * 1019035954347284639208366615450887041 := rfl
  have hBridge21 : ((q11EdgeS003G006082E2U ^ 2) + (q11EdgeS003G006082Y ^ 2)) = N3.frac (4967444919449578977733800088641943197831041) (25475898858682115980209165386272176025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G006082E2LogArgument = N3.frac (4967444919449578977733800088641943197831041) (25475898858682115980209165386272176025000000) := rfl
  have hInt23 : (25475898858682115980209165386272176025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25475898858682115980209165386272176025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4967444919449578977733800088641943197831041 : Int) * 25475898858682115980209165386272176025000000 = (4967444919449578977733800088641943197831041 : Int) * 25475898858682115980209165386272176025000000 := rfl
  have hBridge26 : ((q11EdgeS003G006082E2U ^ 2) + (q11EdgeS003G006082Y ^ 2)) = q11EdgeS003G006082E2LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G006082E2AtanArgument_exact : q11EdgeS003G006082E2U / q11EdgeS003G006082Y = q11EdgeS003G006082E2AtanArgument := by
  have hBridge1 : q11EdgeS003G006082E2U = N3.frac (1930154623495619796929) (5047365536463761605000) := rfl
  have hBridge2 : q11EdgeS003G006082Y = N3.frac (222885445810000000) (1009473107292752321) := rfl
  have hInt3 : (5047365536463761605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1009473107292752321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1114427229050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (222885445810000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1930154623495619796929 : Int) * 1009473107292752321 * (1114427229050000000000 : Int) = (1930154623495619796929 : Int) * 5047365536463761605000 * (222885445810000000 : Int) := rfl
  have hBridge8 : (q11EdgeS003G006082E2U / q11EdgeS003G006082Y) = N3.frac (1930154623495619796929) (1114427229050000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G006082E2AtanArgument = N3.frac (1930154623495619796929) (1114427229050000000000) := rfl
  have hInt10 : (1114427229050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1114427229050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1930154623495619796929 : Int) * 1114427229050000000000 = (1930154623495619796929 : Int) * 1114427229050000000000 := rfl
  have hBridge13 : (q11EdgeS003G006082E2U / q11EdgeS003G006082Y) = q11EdgeS003G006082E2AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G006082E2LogK : Int := -2
def q11EdgeS003G006082E2LogDown : Rat := ((107194715279 : Rat) / 137438953472)
def q11EdgeS003G006082E2LogUp : Rat := ((857557722233 : Rat) / 1099511627776)
def q11EdgeS003G006082E2LogY : Rat := ((-30244238193 : Rat) / 244633668751)
theorem q11EdgeS003G006082E2LogK_exact : logRed q11EdgeS003G006082E2LogArgument = q11EdgeS003G006082E2LogK := by
  have hBridge1 : q11EdgeS003G006082E2LogArgument = N3.frac (4967444919449578977733800088641943197831041) (25475898858682115980209165386272176025000000) := rfl
  have hInt2 : (25475898858682115980209165386272176025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-12614048705516410181131243318865591652053439 : Int) * 4967444919449578977733800088641943197831041 + (2459563546844307484487197991767898824651945 : Int) * 25475898858682115980209165386272176025000000 = 1 := rfl
  have hBridge4 : q11EdgeS003G006082E2LogArgument.num = (4967444919449578977733800088641943197831041 : Int) ∧ q11EdgeS003G006082E2LogArgument.den = (25475898858682115980209165386272176025000000 : Nat) := N3.canonical hInt2 (-12614048705516410181131243318865591652053439) (2459563546844307484487197991767898824651945) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 141 ≤ 4967444919449578977733800088641943197831041 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (4967444919449578977733800088641943197831041 : Nat) < 2 ^ (141 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 4967444919449578977733800088641943197831041 = 141 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 25475898858682115980209165386272176025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (25475898858682115980209165386272176025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 25475898858682115980209165386272176025000000 = 144 := N3.log2 hInt8 hInt9
  have hInt11 : (-3 : Int) < 0 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt12 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge13 : ((2 : Rat) ^ 3) = 8 := by exact_mod_cast hInt12
  have hBridge14 : ((1 : Rat) / 8) = N3.frac (1) (8) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge15 : pow2z (-3 : Int) = ((1 : Rat) / 8) := by rw [root129_pow2z_neg _ hInt11]; change 1 / (2 : Rat) ^ 3 = ((1 : Rat) / 8); rw [hBridge13]
  have hBridge16 : pow2z (-3 : Int) = ((1 : Rat) / 8) := hBridge15
  have hBridge17 : pow2z (-3 : Int) = N3.frac (1) (8) := hBridge16.trans hBridge14
  have hInt18 : (25475898858682115980209165386272176025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3184487357335264497526145673284022003125000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (4967444919449578977733800088641943197831041 : Int) * 8 * (3184487357335264497526145673284022003125000 : Int) = (4967444919449578977733800088641943197831041 : Int) * 25475898858682115980209165386272176025000000 * (1 : Int) := rfl
  have hBridge23 : (q11EdgeS003G006082E2LogArgument / pow2z (-3 : Int)) = N3.frac (4967444919449578977733800088641943197831041) (3184487357335264497526145673284022003125000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge17).trans (N3.div hInt18 hInt21 hInt19 hInt20 hInt22)
  have hBridge24 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hBridge25 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4 : Int) * 1 * (3 : Int) = (4 : Int) * 1 * (3 : Int) := rfl
  have hBridge31 : ((4 : Rat) / (3 : Rat)) = N3.frac (4) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge24 hBridge25).trans (N3.div hInt26 hInt29 hInt27 hInt28 hInt30)
  have hBridge32 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge33 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt34 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (2 : Int) * 1 * (3 : Int) = (2 : Int) * 1 * (3 : Int) := rfl
  have hBridge39 : ((2 : Rat) / (3 : Rat)) = N3.frac (2) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge33).trans (N3.div hInt34 hInt37 hInt35 hInt36 hInt38)
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : 0 < (3184487357335264497526145673284022003125000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3184487357335264497526145673284022003124999 rfl
  have hInt42 : (4 : Int) * 3184487357335264497526145673284022003125000 < (4967444919449578977733800088641943197831041 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2164385329007678943096817572789741580993122 rfl
  have hBridge43 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS003G006082E2LogArgument / pow2z (-3 : Int)) := by simpa only [hBridge31, hBridge23] using N3.lt hInt40 hInt41 hInt42
  have hInt44 : (141 : Int) - 144 = -3 := rfl
  have he : (Nat.log2 q11EdgeS003G006082E2LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G006082E2LogArgument.den : Int) = -3 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 4967444919449578977733800088641943197831041 : Int) - (Nat.log2 25475898858682115980209165386272176025000000 : Int)) = -3
    rw [hBridge7, hBridge10]
    exact hInt44
  exact root129_logRed_upper q11EdgeS003G006082E2LogArgument (-3) he hBridge43
theorem q11EdgeS003G006082E2LogDown_exact : rdn (q11EdgeS003G006082E2LogArgument / pow2z q11EdgeS003G006082E2LogK) = q11EdgeS003G006082E2LogDown := by
  have hInt1 : (-2 : Int) < 0 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1 rfl
  have hInt2 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge3 : ((2 : Rat) ^ 2) = 4 := by exact_mod_cast hInt2
  have hBridge4 : ((1 : Rat) / 4) = N3.frac (1) (4) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : pow2z (-2 : Int) = ((1 : Rat) / 4) := by rw [root129_pow2z_neg _ hInt1]; change 1 / (2 : Rat) ^ 2 = ((1 : Rat) / 4); rw [hBridge3]
  have hBridge6 : pow2z (-2 : Int) = ((1 : Rat) / 4) := hBridge5
  have hBridge7 : pow2z (-2 : Int) = N3.frac (1) (4) := hBridge6.trans hBridge4
  have hBridge8 : pow2z q11EdgeS003G006082E2LogK = pow2z (-2 : Int) := by simp only [q11EdgeS003G006082E2LogK]
  have hBridge9 : pow2z q11EdgeS003G006082E2LogK = N3.frac (1) (4) := hBridge8.trans hBridge7
  have hBridge10 : q11EdgeS003G006082E2LogArgument = N3.frac (4967444919449578977733800088641943197831041) (25475898858682115980209165386272176025000000) := rfl
  have hInt11 : (25475898858682115980209165386272176025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (6368974714670528995052291346568044006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (4967444919449578977733800088641943197831041 : Int) * 4 * (6368974714670528995052291346568044006250000 : Int) = (4967444919449578977733800088641943197831041 : Int) * 25475898858682115980209165386272176025000000 * (1 : Int) := rfl
  have hBridge16 : (q11EdgeS003G006082E2LogArgument / pow2z q11EdgeS003G006082E2LogK) = N3.frac (4967444919449578977733800088641943197831041) (6368974714670528995052291346568044006250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge9).trans (N3.div hInt11 hInt14 hInt12 hInt13 hInt15)
  have hInt17 : 0 < (6368974714670528995052291346568044006250000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt18 : (857557722232 : Int) * 6368974714670528995052291346568044006250000 ≤ (4967444919449578977733800088641943197831041 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5566824430405630181540126275648710580594816 rfl
  have hInt19 : (4967444919449578977733800088641943197831041 : Int) * 1099511627776 < ((857557722232 : Int)+1) * 6368974714670528995052291346568044006250000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 802150284264898813512165070919333425655183 rfl
  have hBridge20 : (rdn (q11EdgeS003G006082E2LogArgument / pow2z q11EdgeS003G006082E2LogK)) = N3.frac (857557722232) 1099511627776 := root129_rdn_cert (857557722232 : Int) hInt17 hBridge16 hInt18 hInt19
  have hBridge21 : q11EdgeS003G006082E2LogDown = N3.frac (107194715279) (137438953472) := rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (857557722232 : Int) * 137438953472 = (107194715279 : Int) * 1099511627776 := rfl
  have hBridge25 : (rdn (q11EdgeS003G006082E2LogArgument / pow2z q11EdgeS003G006082E2LogK)) = q11EdgeS003G006082E2LogDown := by simpa only [hBridge20, hBridge21] using N3.eq hInt22 hInt23 hInt24
  exact hBridge25
theorem q11EdgeS003G006082E2LogUp_exact : rup (q11EdgeS003G006082E2LogArgument / pow2z q11EdgeS003G006082E2LogK) = q11EdgeS003G006082E2LogUp := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge2 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge8 : ((1 : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hInt9 : (-2 : Int) < 0 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1 rfl
  have hInt10 : (-(-2 : Int)).toNat = 2 := by decide +kernel
  have hInt11 : (2 : Nat) ^ 2 = 4 := rfl
  have hBridge12 : (2 : Rat) ^ 2 = 4 := by exact_mod_cast hInt11
  have hBridge13 : pow2z (-2 : Int) = ((1 : Rat) / (4 : Rat)) := by rw [root129_pow2z_neg _ hInt9, hInt10, hBridge12]
  have hBridge14 : pow2z (-2 : Int) = N3.frac (1) (4) := hBridge13.trans hBridge8
  have hBridge15 : pow2z q11EdgeS003G006082E2LogK = pow2z (-2 : Int) := by simp only [q11EdgeS003G006082E2LogK]
  have hBridge16 : pow2z q11EdgeS003G006082E2LogK = N3.frac (1) (4) := hBridge15.trans hBridge14
  have hBridge17 : q11EdgeS003G006082E2LogArgument = N3.frac (4967444919449578977733800088641943197831041) (25475898858682115980209165386272176025000000) := rfl
  have hInt18 : (25475898858682115980209165386272176025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (6368974714670528995052291346568044006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (4967444919449578977733800088641943197831041 : Int) * 4 * (6368974714670528995052291346568044006250000 : Int) = (4967444919449578977733800088641943197831041 : Int) * 25475898858682115980209165386272176025000000 * (1 : Int) := rfl
  have hBridge23 : (q11EdgeS003G006082E2LogArgument / pow2z q11EdgeS003G006082E2LogK) = N3.frac (4967444919449578977733800088641943197831041) (6368974714670528995052291346568044006250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge17 hBridge16).trans (N3.div hInt18 hInt21 hInt19 hInt20 hInt22)
  have hInt24 : 0 < (6368974714670528995052291346568044006250000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt25 : ((857557722233 : Int)-1) * 6368974714670528995052291346568044006250000 < (4967444919449578977733800088641943197831041 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5566824430405630181540126275648710580594815 rfl
  have hInt26 : (4967444919449578977733800088641943197831041 : Int) * 1099511627776 ≤ (857557722233 : Int) * 6368974714670528995052291346568044006250000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 802150284264898813512165070919333425655184 rfl
  have hBridge27 : (rup (q11EdgeS003G006082E2LogArgument / pow2z q11EdgeS003G006082E2LogK)) = N3.frac (857557722233) 1099511627776 := root129_rup_cert (857557722233 : Int) hInt24 hBridge23 hInt25 hInt26
  have hBridge28 : q11EdgeS003G006082E2LogUp = N3.frac (857557722233) (1099511627776) := rfl
  have hInt29 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (857557722233 : Int) * 1099511627776 = (857557722233 : Int) * 1099511627776 := rfl
  have hBridge32 : (rup (q11EdgeS003G006082E2LogArgument / pow2z q11EdgeS003G006082E2LogK)) = q11EdgeS003G006082E2LogUp := by simpa only [hBridge27, hBridge28] using N3.eq hInt29 hInt30 hInt31
  exact hBridge32
theorem q11EdgeS003G006082E2LogY_exact : logCoordinate q11EdgeS003G006082E2LogDown = q11EdgeS003G006082E2LogY := by
  have hBridge1 : q11EdgeS003G006082E2LogDown = N3.frac (107194715279) (137438953472) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((107194715279 : Int) * 1 - (1 : Int) * 137438953472) * (137438953472 : Int) = (-30244238193 : Int) * 137438953472 * 1 := rfl
  have hBridge7 : (q11EdgeS003G006082E2LogDown - (1 : Rat)) = N3.frac (-30244238193) (137438953472) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((107194715279 : Int) * 1 + (1 : Int) * 137438953472) * (137438953472 : Int) = (244633668751 : Int) * 137438953472 * 1 := rfl
  have hBridge13 : (q11EdgeS003G006082E2LogDown + (1 : Rat)) = N3.frac (244633668751) (137438953472) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (244633668751 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (244633668751 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-30244238193 : Int) * 137438953472 * (244633668751 : Int) = (-30244238193 : Int) * 137438953472 * (244633668751 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G006082E2LogDown - (1 : Rat)) / (q11EdgeS003G006082E2LogDown + (1 : Rat))) = N3.frac (-30244238193) (244633668751) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G006082E2LogDown = ((q11EdgeS003G006082E2LogDown - (1 : Rat)) / (q11EdgeS003G006082E2LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G006082E2LogDown = N3.frac (-30244238193) (244633668751) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G006082E2LogY = N3.frac (-30244238193) (244633668751) := rfl
  have hInt23 : (244633668751 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (244633668751 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-30244238193 : Int) * 244633668751 = (-30244238193 : Int) * 244633668751 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G006082E2LogDown = q11EdgeS003G006082E2LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G006082E2LogH0 : Rat := ((297064307471197138825311164854094465875935873958573647801846696498622169641945978660962996664484992810740317073566092 : Rat) / 295544590011762758844195427169989289361547826063053607617554766502456570187376607344637175774428683894913438257500385)
def q11EdgeS003G006082E2LogH1 : Rat := ((4984238415552752256530731772250344673635567701404654144652636239578670908001977985009264580129 : Rat) / 14815346451947133811950393017744677711465002995361575392225002430394541864461949837151818001155)
def q11EdgeS003G006082E2LogH2 : Rat := ((16686308888753663069099721162078794073386967627387389617720258266054752 : Rat) / 82519787353496428517597361884201530372027268623919082952970512954500385)
def q11EdgeS003G006082E2LogH3 : Rat := ((39870698216733978012679524377387981946871997815 : Rat) / 275775473504555791865934847631697797565060600077)
def q11EdgeS003G006082E2LogH4 : Rat := ((666534376247188212047252 : Rat) / 5924717556770825396100099)
def q11EdgeS003G006082E2LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G006082E2LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G006082E2LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G006082E2LogP1 : Rat := ((914713943874919905249 : Rat) / 59845631886573993900001)
def q11EdgeS003G006082E2LogP2 : Rat := ((836701599119210122444483214214919137752001 : Rat) / 3581499655903321972284868151061010357987800001)
def q11EdgeS003G006082E2LogP3 : Rat := ((765342619576784901969772141656691275962981012774120493780153249 : Rat) / 214337110009081632513239900997926052914356541880309306371351981700001)
def q11EdgeS003G006082E2LogP4 : Rat := ((700069565968643401146780841417793425010191621281125384150670514594491581451779504001 : Rat) / 12827139785235613690000340275103617066203465796849848824437231541467135813386969555975600001)
def q11EdgeS003G006082E2LogP5 : Rat := ((640363393673981218148896664646538125865171511320192951764465445591759813518893540572458075445995136401249 : Rat) / 767648285744838334660247862779192959380643704059879500305337055850536545941237941154901755258256321804969969500001)
def q11EdgeS003G006082E2LogP6 : Rat := ((585749325340655296279088162597821859416402584648784725262680343282654322355088876273379849182370851364644261071502605925256001 : Rat) / 45940396727045161734022230282268708431314907720361288733953982757200604250991725839645971022898286497531274835089455331129877593963400001)
theorem q11EdgeS003G006082E2LogH6_exact : hsum (q11EdgeS003G006082E2LogY ^ 2) 6 0 = q11EdgeS003G006082E2LogH6 := by
  have hBridge1 : q11EdgeS003G006082E2LogY = N3.frac (-30244238193) (244633668751) := rfl
  have hInt2 : (244633668751 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (244633668751 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (59845631886573993900001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-30244238193 : Int) * (-30244238193 : Int) * (59845631886573993900001 : Int) = (914713943874919905249 : Int) * 244633668751 * 244633668751 := rfl
  have hBridge6 : (q11EdgeS003G006082E2LogY * q11EdgeS003G006082E2LogY) = N3.frac (914713943874919905249) (59845631886573993900001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G006082E2LogY ^ 2) = (q11EdgeS003G006082E2LogY * q11EdgeS003G006082E2LogY) := pow_two q11EdgeS003G006082E2LogY
  have hBridge8 : (q11EdgeS003G006082E2LogY ^ 2) = N3.frac (914713943874919905249) (59845631886573993900001) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G006082E2LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G006082E2LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G006082E2LogH5_exact : hsum (q11EdgeS003G006082E2LogY ^ 2) 5 1 = q11EdgeS003G006082E2LogH5 := by
  have hBridge1 : q11EdgeS003G006082E2LogY = N3.frac (-30244238193) (244633668751) := rfl
  have hInt2 : (244633668751 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (244633668751 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (59845631886573993900001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-30244238193 : Int) * (-30244238193 : Int) * (59845631886573993900001 : Int) = (914713943874919905249 : Int) * 244633668751 * 244633668751 := rfl
  have hBridge6 : (q11EdgeS003G006082E2LogY * q11EdgeS003G006082E2LogY) = N3.frac (914713943874919905249) (59845631886573993900001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G006082E2LogY ^ 2) = (q11EdgeS003G006082E2LogY * q11EdgeS003G006082E2LogY) := pow_two q11EdgeS003G006082E2LogY
  have hBridge8 : (q11EdgeS003G006082E2LogY ^ 2) = N3.frac (914713943874919905249) (59845631886573993900001) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G006082E2LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G006082E2LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (59845631886573993900001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (914713943874919905249 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 59845631886573993900001 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G006082E2LogY ^ 2) * q11EdgeS003G006082E2LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G006082E2LogY ^ 2) * q11EdgeS003G006082E2LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G006082E2LogY ^ 2) * q11EdgeS003G006082E2LogH6)) = q11EdgeS003G006082E2LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G006082E2LogY ^ 2) 5 0 q11EdgeS003G006082E2LogH6 q11EdgeS003G006082E2LogH5 q11EdgeS003G006082E2LogH6_exact hBridge32
theorem q11EdgeS003G006082E2LogH4_exact : hsum (q11EdgeS003G006082E2LogY ^ 2) 4 2 = q11EdgeS003G006082E2LogH4 := by
  have hBridge1 : q11EdgeS003G006082E2LogY = N3.frac (-30244238193) (244633668751) := rfl
  have hInt2 : (244633668751 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (244633668751 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (59845631886573993900001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-30244238193 : Int) * (-30244238193 : Int) * (59845631886573993900001 : Int) = (914713943874919905249 : Int) * 244633668751 * 244633668751 := rfl
  have hBridge6 : (q11EdgeS003G006082E2LogY * q11EdgeS003G006082E2LogY) = N3.frac (914713943874919905249) (59845631886573993900001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G006082E2LogY ^ 2) = (q11EdgeS003G006082E2LogY * q11EdgeS003G006082E2LogY) := pow_two q11EdgeS003G006082E2LogY
  have hBridge8 : (q11EdgeS003G006082E2LogY ^ 2) = N3.frac (914713943874919905249) (59845631886573993900001) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G006082E2LogH4 = N3.frac (666534376247188212047252) (5924717556770825396100099) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G006082E2LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (59845631886573993900001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (658301950752313932900011 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (914713943874919905249 : Int) * (1 : Int) * (658301950752313932900011 : Int) = (914713943874919905249 : Int) * 59845631886573993900001 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G006082E2LogY ^ 2) * q11EdgeS003G006082E2LogH5) = N3.frac (914713943874919905249) (658301950752313932900011) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (658301950752313932900011 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (5924717556770825396100099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 658301950752313932900011 + (914713943874919905249 : Int) * 9) * (5924717556770825396100099 : Int) = (666534376247188212047252 : Int) * 9 * 658301950752313932900011 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G006082E2LogY ^ 2) * q11EdgeS003G006082E2LogH5)) = N3.frac (666534376247188212047252) (5924717556770825396100099) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (5924717556770825396100099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (5924717556770825396100099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (666534376247188212047252 : Int) * 5924717556770825396100099 = (666534376247188212047252 : Int) * 5924717556770825396100099 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G006082E2LogY ^ 2) * q11EdgeS003G006082E2LogH5)) = q11EdgeS003G006082E2LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G006082E2LogY ^ 2) 4 1 q11EdgeS003G006082E2LogH5 q11EdgeS003G006082E2LogH4 q11EdgeS003G006082E2LogH5_exact hBridge32
theorem q11EdgeS003G006082E2LogH3_exact : hsum (q11EdgeS003G006082E2LogY ^ 2) 3 3 = q11EdgeS003G006082E2LogH3 := by
  have hBridge1 : q11EdgeS003G006082E2LogY = N3.frac (-30244238193) (244633668751) := rfl
  have hInt2 : (244633668751 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (244633668751 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (59845631886573993900001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-30244238193 : Int) * (-30244238193 : Int) * (59845631886573993900001 : Int) = (914713943874919905249 : Int) * 244633668751 * 244633668751 := rfl
  have hBridge6 : (q11EdgeS003G006082E2LogY * q11EdgeS003G006082E2LogY) = N3.frac (914713943874919905249) (59845631886573993900001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G006082E2LogY ^ 2) = (q11EdgeS003G006082E2LogY * q11EdgeS003G006082E2LogY) := pow_two q11EdgeS003G006082E2LogY
  have hBridge8 : (q11EdgeS003G006082E2LogY ^ 2) = N3.frac (914713943874919905249) (59845631886573993900001) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G006082E2LogH3 = N3.frac (39870698216733978012679524377387981946871997815) (275775473504555791865934847631697797565060600077) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G006082E2LogH4 = N3.frac (666534376247188212047252) (5924717556770825396100099) := rfl
  have hInt19 : (59845631886573993900001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (5924717556770825396100099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (39396496214936541695133549661671113937865800011 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (914713943874919905249 : Int) * (666534376247188212047252 : Int) * (39396496214936541695133549661671113937865800011 : Int) = (67743143113919473935139245102409715572313972 : Int) * 59845631886573993900001 * 5924717556770825396100099 := rfl
  have hBridge23 : ((q11EdgeS003G006082E2LogY ^ 2) * q11EdgeS003G006082E2LogH4) = N3.frac (67743143113919473935139245102409715572313972) (39396496214936541695133549661671113937865800011) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (39396496214936541695133549661671113937865800011 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (275775473504555791865934847631697797565060600077 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 39396496214936541695133549661671113937865800011 + (67743143113919473935139245102409715572313972 : Int) * 7) * (275775473504555791865934847631697797565060600077 : Int) = (39870698216733978012679524377387981946871997815 : Int) * 7 * 39396496214936541695133549661671113937865800011 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G006082E2LogY ^ 2) * q11EdgeS003G006082E2LogH4)) = N3.frac (39870698216733978012679524377387981946871997815) (275775473504555791865934847631697797565060600077) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (275775473504555791865934847631697797565060600077 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (275775473504555791865934847631697797565060600077 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (39870698216733978012679524377387981946871997815 : Int) * 275775473504555791865934847631697797565060600077 = (39870698216733978012679524377387981946871997815 : Int) * 275775473504555791865934847631697797565060600077 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G006082E2LogY ^ 2) * q11EdgeS003G006082E2LogH4)) = q11EdgeS003G006082E2LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G006082E2LogY ^ 2) 3 2 q11EdgeS003G006082E2LogH4 q11EdgeS003G006082E2LogH3 q11EdgeS003G006082E2LogH4_exact hBridge32
theorem q11EdgeS003G006082E2LogH2_exact : hsum (q11EdgeS003G006082E2LogY ^ 2) 2 4 = q11EdgeS003G006082E2LogH2 := by
  have hBridge1 : q11EdgeS003G006082E2LogY = N3.frac (-30244238193) (244633668751) := rfl
  have hInt2 : (244633668751 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (244633668751 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (59845631886573993900001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-30244238193 : Int) * (-30244238193 : Int) * (59845631886573993900001 : Int) = (914713943874919905249 : Int) * 244633668751 * 244633668751 := rfl
  have hBridge6 : (q11EdgeS003G006082E2LogY * q11EdgeS003G006082E2LogY) = N3.frac (914713943874919905249) (59845631886573993900001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G006082E2LogY ^ 2) = (q11EdgeS003G006082E2LogY * q11EdgeS003G006082E2LogY) := pow_two q11EdgeS003G006082E2LogY
  have hBridge8 : (q11EdgeS003G006082E2LogY ^ 2) = N3.frac (914713943874919905249) (59845631886573993900001) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G006082E2LogH2 = N3.frac (16686308888753663069099721162078794073386967627387389617720258266054752) (82519787353496428517597361884201530372027268623919082952970512954500385) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G006082E2LogH3 = N3.frac (39870698216733978012679524377387981946871997815) (275775473504555791865934847631697797565060600077) := rfl
  have hInt19 : (59845631886573993900001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (275775473504555791865934847631697797565060600077 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (16503957470699285703519472376840306074405453724783816590594102590900077 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (914713943874919905249 : Int) * (39870698216733978012679524377387981946871997815 : Int) * (16503957470699285703519472376840306074405453724783816590594102590900077 : Int) = (36470283610875473116049757047697599796302780520714605425231135030935 : Int) * 59845631886573993900001 * 275775473504555791865934847631697797565060600077 := rfl
  have hBridge23 : ((q11EdgeS003G006082E2LogY ^ 2) * q11EdgeS003G006082E2LogH3) = N3.frac (36470283610875473116049757047697599796302780520714605425231135030935) (16503957470699285703519472376840306074405453724783816590594102590900077) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (16503957470699285703519472376840306074405453724783816590594102590900077 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (82519787353496428517597361884201530372027268623919082952970512954500385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 16503957470699285703519472376840306074405453724783816590594102590900077 + (36470283610875473116049757047697599796302780520714605425231135030935 : Int) * 5) * (82519787353496428517597361884201530372027268623919082952970512954500385 : Int) = (16686308888753663069099721162078794073386967627387389617720258266054752 : Int) * 5 * 16503957470699285703519472376840306074405453724783816590594102590900077 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G006082E2LogY ^ 2) * q11EdgeS003G006082E2LogH3)) = N3.frac (16686308888753663069099721162078794073386967627387389617720258266054752) (82519787353496428517597361884201530372027268623919082952970512954500385) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (82519787353496428517597361884201530372027268623919082952970512954500385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (82519787353496428517597361884201530372027268623919082952970512954500385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (16686308888753663069099721162078794073386967627387389617720258266054752 : Int) * 82519787353496428517597361884201530372027268623919082952970512954500385 = (16686308888753663069099721162078794073386967627387389617720258266054752 : Int) * 82519787353496428517597361884201530372027268623919082952970512954500385 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G006082E2LogY ^ 2) * q11EdgeS003G006082E2LogH3)) = q11EdgeS003G006082E2LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G006082E2LogY ^ 2) 2 3 q11EdgeS003G006082E2LogH3 q11EdgeS003G006082E2LogH2 q11EdgeS003G006082E2LogH3_exact hBridge32
theorem q11EdgeS003G006082E2LogH1_exact : hsum (q11EdgeS003G006082E2LogY ^ 2) 1 5 = q11EdgeS003G006082E2LogH1 := by
  have hBridge1 : q11EdgeS003G006082E2LogY = N3.frac (-30244238193) (244633668751) := rfl
  have hInt2 : (244633668751 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (244633668751 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (59845631886573993900001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-30244238193 : Int) * (-30244238193 : Int) * (59845631886573993900001 : Int) = (914713943874919905249 : Int) * 244633668751 * 244633668751 := rfl
  have hBridge6 : (q11EdgeS003G006082E2LogY * q11EdgeS003G006082E2LogY) = N3.frac (914713943874919905249) (59845631886573993900001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G006082E2LogY ^ 2) = (q11EdgeS003G006082E2LogY * q11EdgeS003G006082E2LogY) := pow_two q11EdgeS003G006082E2LogY
  have hBridge8 : (q11EdgeS003G006082E2LogY ^ 2) = N3.frac (914713943874919905249) (59845631886573993900001) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G006082E2LogH1 = N3.frac (4984238415552752256530731772250344673635567701404654144652636239578670908001977985009264580129) (14815346451947133811950393017744677711465002995361575392225002430394541864461949837151818001155) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G006082E2LogH2 = N3.frac (16686308888753663069099721162078794073386967627387389617720258266054752) (82519787353496428517597361884201530372027268623919082952970512954500385) := rfl
  have hInt19 : (59845631886573993900001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (82519787353496428517597361884201530372027268623919082952970512954500385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4938448817315711270650131005914892570488334331787191797408334143464847288153983279050606000385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (914713943874919905249 : Int) * (16686308888753663069099721162078794073386967627387389617720258266054752 : Int) * (4938448817315711270650131005914892570488334331787191797408334143464847288153983279050606000385 : Int) = (15263199412346995293533588778484034382411123205820782414767365371274539949331568652886193248 : Int) * 59845631886573993900001 * 82519787353496428517597361884201530372027268623919082952970512954500385 := rfl
  have hBridge23 : ((q11EdgeS003G006082E2LogY ^ 2) * q11EdgeS003G006082E2LogH2) = N3.frac (15263199412346995293533588778484034382411123205820782414767365371274539949331568652886193248) (4938448817315711270650131005914892570488334331787191797408334143464847288153983279050606000385) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4938448817315711270650131005914892570488334331787191797408334143464847288153983279050606000385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (14815346451947133811950393017744677711465002995361575392225002430394541864461949837151818001155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 4938448817315711270650131005914892570488334331787191797408334143464847288153983279050606000385 + (15263199412346995293533588778484034382411123205820782414767365371274539949331568652886193248 : Int) * 3) * (14815346451947133811950393017744677711465002995361575392225002430394541864461949837151818001155 : Int) = (4984238415552752256530731772250344673635567701404654144652636239578670908001977985009264580129 : Int) * 3 * 4938448817315711270650131005914892570488334331787191797408334143464847288153983279050606000385 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G006082E2LogY ^ 2) * q11EdgeS003G006082E2LogH2)) = N3.frac (4984238415552752256530731772250344673635567701404654144652636239578670908001977985009264580129) (14815346451947133811950393017744677711465002995361575392225002430394541864461949837151818001155) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (14815346451947133811950393017744677711465002995361575392225002430394541864461949837151818001155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (14815346451947133811950393017744677711465002995361575392225002430394541864461949837151818001155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (4984238415552752256530731772250344673635567701404654144652636239578670908001977985009264580129 : Int) * 14815346451947133811950393017744677711465002995361575392225002430394541864461949837151818001155 = (4984238415552752256530731772250344673635567701404654144652636239578670908001977985009264580129 : Int) * 14815346451947133811950393017744677711465002995361575392225002430394541864461949837151818001155 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G006082E2LogY ^ 2) * q11EdgeS003G006082E2LogH2)) = q11EdgeS003G006082E2LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G006082E2LogY ^ 2) 1 4 q11EdgeS003G006082E2LogH2 q11EdgeS003G006082E2LogH1 q11EdgeS003G006082E2LogH2_exact hBridge32
theorem q11EdgeS003G006082E2LogH0_exact : hsum (q11EdgeS003G006082E2LogY ^ 2) 0 6 = q11EdgeS003G006082E2LogH0 := by
  have hBridge1 : q11EdgeS003G006082E2LogY = N3.frac (-30244238193) (244633668751) := rfl
  have hInt2 : (244633668751 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (244633668751 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (59845631886573993900001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-30244238193 : Int) * (-30244238193 : Int) * (59845631886573993900001 : Int) = (914713943874919905249 : Int) * 244633668751 * 244633668751 := rfl
  have hBridge6 : (q11EdgeS003G006082E2LogY * q11EdgeS003G006082E2LogY) = N3.frac (914713943874919905249) (59845631886573993900001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G006082E2LogY ^ 2) = (q11EdgeS003G006082E2LogY * q11EdgeS003G006082E2LogY) := pow_two q11EdgeS003G006082E2LogY
  have hBridge8 : (q11EdgeS003G006082E2LogY ^ 2) = N3.frac (914713943874919905249) (59845631886573993900001) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G006082E2LogH0 = N3.frac (297064307471197138825311164854094465875935873958573647801846696498622169641945978660962996664484992810740317073566092) (295544590011762758844195427169989289361547826063053607617554766502456570187376607344637175774428683894913438257500385) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G006082E2LogH1 = N3.frac (4984238415552752256530731772250344673635567701404654144652636239578670908001977985009264580129) (14815346451947133811950393017744677711465002995361575392225002430394541864461949837151818001155) := rfl
  have hInt19 : (59845631886573993900001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (14815346451947133811950393017744677711465002995361575392225002430394541864461949837151818001155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (295544590011762758844195427169989289361547826063053607617554766502456570187376607344637175774428683894913438257500385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (914713943874919905249 : Int) * (4984238415552752256530731772250344673635567701404654144652636239578670908001977985009264580129 : Int) * (295544590011762758844195427169989289361547826063053607617554766502456570187376607344637175774428683894913438257500385 : Int) = (1519717459434379981115737684105176514388047895520040184291929996165599454569371316325820890056308915826878816065707 : Int) * 59845631886573993900001 * 14815346451947133811950393017744677711465002995361575392225002430394541864461949837151818001155 := rfl
  have hBridge23 : ((q11EdgeS003G006082E2LogY ^ 2) * q11EdgeS003G006082E2LogH1) = N3.frac (1519717459434379981115737684105176514388047895520040184291929996165599454569371316325820890056308915826878816065707) (295544590011762758844195427169989289361547826063053607617554766502456570187376607344637175774428683894913438257500385) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (295544590011762758844195427169989289361547826063053607617554766502456570187376607344637175774428683894913438257500385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (295544590011762758844195427169989289361547826063053607617554766502456570187376607344637175774428683894913438257500385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 295544590011762758844195427169989289361547826063053607617554766502456570187376607344637175774428683894913438257500385 + (1519717459434379981115737684105176514388047895520040184291929996165599454569371316325820890056308915826878816065707 : Int) * 1) * (295544590011762758844195427169989289361547826063053607617554766502456570187376607344637175774428683894913438257500385 : Int) = (297064307471197138825311164854094465875935873958573647801846696498622169641945978660962996664484992810740317073566092 : Int) * 1 * 295544590011762758844195427169989289361547826063053607617554766502456570187376607344637175774428683894913438257500385 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G006082E2LogY ^ 2) * q11EdgeS003G006082E2LogH1)) = N3.frac (297064307471197138825311164854094465875935873958573647801846696498622169641945978660962996664484992810740317073566092) (295544590011762758844195427169989289361547826063053607617554766502456570187376607344637175774428683894913438257500385) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (295544590011762758844195427169989289361547826063053607617554766502456570187376607344637175774428683894913438257500385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (295544590011762758844195427169989289361547826063053607617554766502456570187376607344637175774428683894913438257500385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (297064307471197138825311164854094465875935873958573647801846696498622169641945978660962996664484992810740317073566092 : Int) * 295544590011762758844195427169989289361547826063053607617554766502456570187376607344637175774428683894913438257500385 = (297064307471197138825311164854094465875935873958573647801846696498622169641945978660962996664484992810740317073566092 : Int) * 295544590011762758844195427169989289361547826063053607617554766502456570187376607344637175774428683894913438257500385 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G006082E2LogY ^ 2) * q11EdgeS003G006082E2LogH1)) = q11EdgeS003G006082E2LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G006082E2LogY ^ 2) 0 5 q11EdgeS003G006082E2LogH1 q11EdgeS003G006082E2LogH0 q11EdgeS003G006082E2LogH1_exact hBridge32
theorem q11EdgeS003G006082E2LogP0_exact : (q11EdgeS003G006082E2LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G006082E2LogP0 := by
  have hBridge1 : q11EdgeS003G006082E2LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G006082E2LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G006082E2LogP1_exact : (q11EdgeS003G006082E2LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G006082E2LogP1 := by
  have hBridge1 : q11EdgeS003G006082E2LogP1 = N3.frac (914713943874919905249) (59845631886573993900001) := rfl
  have hBridge2 : q11EdgeS003G006082E2LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G006082E2LogY = N3.frac (-30244238193) (244633668751) := rfl
  have hInt4 : (244633668751 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (244633668751 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (59845631886573993900001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-30244238193 : Int) * (-30244238193 : Int) * (59845631886573993900001 : Int) = (914713943874919905249 : Int) * 244633668751 * 244633668751 := rfl
  have hBridge8 : (q11EdgeS003G006082E2LogY * q11EdgeS003G006082E2LogY) = N3.frac (914713943874919905249) (59845631886573993900001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G006082E2LogY ^ 2) = (q11EdgeS003G006082E2LogY * q11EdgeS003G006082E2LogY) := pow_two q11EdgeS003G006082E2LogY
  have hBridge10 : (q11EdgeS003G006082E2LogY ^ 2) = N3.frac (914713943874919905249) (59845631886573993900001) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (59845631886573993900001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (59845631886573993900001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (914713943874919905249 : Int) * (59845631886573993900001 : Int) = (914713943874919905249 : Int) * 1 * 59845631886573993900001 := rfl
  have hBridge15 : (q11EdgeS003G006082E2LogP0 * (q11EdgeS003G006082E2LogY ^ 2)) = N3.frac (914713943874919905249) (59845631886573993900001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (59845631886573993900001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (59845631886573993900001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (914713943874919905249 : Int) * 59845631886573993900001 = (914713943874919905249 : Int) * 59845631886573993900001 := rfl
  have hBridge19 : (q11EdgeS003G006082E2LogP0 * (q11EdgeS003G006082E2LogY ^ 2)) = q11EdgeS003G006082E2LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G006082E2LogY ^ 2) 0 q11EdgeS003G006082E2LogP0 q11EdgeS003G006082E2LogP1 q11EdgeS003G006082E2LogP0_exact hBridge19
theorem q11EdgeS003G006082E2LogP2_exact : (q11EdgeS003G006082E2LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G006082E2LogP2 := by
  have hBridge1 : q11EdgeS003G006082E2LogP2 = N3.frac (836701599119210122444483214214919137752001) (3581499655903321972284868151061010357987800001) := rfl
  have hBridge2 : q11EdgeS003G006082E2LogP1 = N3.frac (914713943874919905249) (59845631886573993900001) := rfl
  have hBridge3 : q11EdgeS003G006082E2LogY = N3.frac (-30244238193) (244633668751) := rfl
  have hInt4 : (244633668751 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (244633668751 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (59845631886573993900001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-30244238193 : Int) * (-30244238193 : Int) * (59845631886573993900001 : Int) = (914713943874919905249 : Int) * 244633668751 * 244633668751 := rfl
  have hBridge8 : (q11EdgeS003G006082E2LogY * q11EdgeS003G006082E2LogY) = N3.frac (914713943874919905249) (59845631886573993900001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G006082E2LogY ^ 2) = (q11EdgeS003G006082E2LogY * q11EdgeS003G006082E2LogY) := pow_two q11EdgeS003G006082E2LogY
  have hBridge10 : (q11EdgeS003G006082E2LogY ^ 2) = N3.frac (914713943874919905249) (59845631886573993900001) := hBridge9.trans hBridge8
  have hInt11 : (59845631886573993900001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (59845631886573993900001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3581499655903321972284868151061010357987800001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (914713943874919905249 : Int) * (914713943874919905249 : Int) * (3581499655903321972284868151061010357987800001 : Int) = (836701599119210122444483214214919137752001 : Int) * 59845631886573993900001 * 59845631886573993900001 := rfl
  have hBridge15 : (q11EdgeS003G006082E2LogP1 * (q11EdgeS003G006082E2LogY ^ 2)) = N3.frac (836701599119210122444483214214919137752001) (3581499655903321972284868151061010357987800001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3581499655903321972284868151061010357987800001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3581499655903321972284868151061010357987800001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (836701599119210122444483214214919137752001 : Int) * 3581499655903321972284868151061010357987800001 = (836701599119210122444483214214919137752001 : Int) * 3581499655903321972284868151061010357987800001 := rfl
  have hBridge19 : (q11EdgeS003G006082E2LogP1 * (q11EdgeS003G006082E2LogY ^ 2)) = q11EdgeS003G006082E2LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G006082E2LogY ^ 2) 1 q11EdgeS003G006082E2LogP1 q11EdgeS003G006082E2LogP2 q11EdgeS003G006082E2LogP1_exact hBridge19
theorem q11EdgeS003G006082E2LogP3_exact : (q11EdgeS003G006082E2LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G006082E2LogP3 := by
  have hBridge1 : q11EdgeS003G006082E2LogP3 = N3.frac (765342619576784901969772141656691275962981012774120493780153249) (214337110009081632513239900997926052914356541880309306371351981700001) := rfl
  have hBridge2 : q11EdgeS003G006082E2LogP2 = N3.frac (836701599119210122444483214214919137752001) (3581499655903321972284868151061010357987800001) := rfl
  have hBridge3 : q11EdgeS003G006082E2LogY = N3.frac (-30244238193) (244633668751) := rfl
  have hInt4 : (244633668751 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (244633668751 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (59845631886573993900001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-30244238193 : Int) * (-30244238193 : Int) * (59845631886573993900001 : Int) = (914713943874919905249 : Int) * 244633668751 * 244633668751 := rfl
  have hBridge8 : (q11EdgeS003G006082E2LogY * q11EdgeS003G006082E2LogY) = N3.frac (914713943874919905249) (59845631886573993900001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G006082E2LogY ^ 2) = (q11EdgeS003G006082E2LogY * q11EdgeS003G006082E2LogY) := pow_two q11EdgeS003G006082E2LogY
  have hBridge10 : (q11EdgeS003G006082E2LogY ^ 2) = N3.frac (914713943874919905249) (59845631886573993900001) := hBridge9.trans hBridge8
  have hInt11 : (3581499655903321972284868151061010357987800001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (59845631886573993900001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (214337110009081632513239900997926052914356541880309306371351981700001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (836701599119210122444483214214919137752001 : Int) * (914713943874919905249 : Int) * (214337110009081632513239900997926052914356541880309306371351981700001 : Int) = (765342619576784901969772141656691275962981012774120493780153249 : Int) * 3581499655903321972284868151061010357987800001 * 59845631886573993900001 := rfl
  have hBridge15 : (q11EdgeS003G006082E2LogP2 * (q11EdgeS003G006082E2LogY ^ 2)) = N3.frac (765342619576784901969772141656691275962981012774120493780153249) (214337110009081632513239900997926052914356541880309306371351981700001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (214337110009081632513239900997926052914356541880309306371351981700001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (214337110009081632513239900997926052914356541880309306371351981700001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (765342619576784901969772141656691275962981012774120493780153249 : Int) * 214337110009081632513239900997926052914356541880309306371351981700001 = (765342619576784901969772141656691275962981012774120493780153249 : Int) * 214337110009081632513239900997926052914356541880309306371351981700001 := rfl
  have hBridge19 : (q11EdgeS003G006082E2LogP2 * (q11EdgeS003G006082E2LogY ^ 2)) = q11EdgeS003G006082E2LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G006082E2LogY ^ 2) 2 q11EdgeS003G006082E2LogP2 q11EdgeS003G006082E2LogP3 q11EdgeS003G006082E2LogP2_exact hBridge19
theorem q11EdgeS003G006082E2LogP4_exact : (q11EdgeS003G006082E2LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G006082E2LogP4 := by
  have hBridge1 : q11EdgeS003G006082E2LogP4 = N3.frac (700069565968643401146780841417793425010191621281125384150670514594491581451779504001) (12827139785235613690000340275103617066203465796849848824437231541467135813386969555975600001) := rfl
  have hBridge2 : q11EdgeS003G006082E2LogP3 = N3.frac (765342619576784901969772141656691275962981012774120493780153249) (214337110009081632513239900997926052914356541880309306371351981700001) := rfl
  have hBridge3 : q11EdgeS003G006082E2LogY = N3.frac (-30244238193) (244633668751) := rfl
  have hInt4 : (244633668751 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (244633668751 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (59845631886573993900001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-30244238193 : Int) * (-30244238193 : Int) * (59845631886573993900001 : Int) = (914713943874919905249 : Int) * 244633668751 * 244633668751 := rfl
  have hBridge8 : (q11EdgeS003G006082E2LogY * q11EdgeS003G006082E2LogY) = N3.frac (914713943874919905249) (59845631886573993900001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G006082E2LogY ^ 2) = (q11EdgeS003G006082E2LogY * q11EdgeS003G006082E2LogY) := pow_two q11EdgeS003G006082E2LogY
  have hBridge10 : (q11EdgeS003G006082E2LogY ^ 2) = N3.frac (914713943874919905249) (59845631886573993900001) := hBridge9.trans hBridge8
  have hInt11 : (214337110009081632513239900997926052914356541880309306371351981700001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (59845631886573993900001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (12827139785235613690000340275103617066203465796849848824437231541467135813386969555975600001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (765342619576784901969772141656691275962981012774120493780153249 : Int) * (914713943874919905249 : Int) * (12827139785235613690000340275103617066203465796849848824437231541467135813386969555975600001 : Int) = (700069565968643401146780841417793425010191621281125384150670514594491581451779504001 : Int) * 214337110009081632513239900997926052914356541880309306371351981700001 * 59845631886573993900001 := rfl
  have hBridge15 : (q11EdgeS003G006082E2LogP3 * (q11EdgeS003G006082E2LogY ^ 2)) = N3.frac (700069565968643401146780841417793425010191621281125384150670514594491581451779504001) (12827139785235613690000340275103617066203465796849848824437231541467135813386969555975600001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (12827139785235613690000340275103617066203465796849848824437231541467135813386969555975600001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (12827139785235613690000340275103617066203465796849848824437231541467135813386969555975600001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (700069565968643401146780841417793425010191621281125384150670514594491581451779504001 : Int) * 12827139785235613690000340275103617066203465796849848824437231541467135813386969555975600001 = (700069565968643401146780841417793425010191621281125384150670514594491581451779504001 : Int) * 12827139785235613690000340275103617066203465796849848824437231541467135813386969555975600001 := rfl
  have hBridge19 : (q11EdgeS003G006082E2LogP3 * (q11EdgeS003G006082E2LogY ^ 2)) = q11EdgeS003G006082E2LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G006082E2LogY ^ 2) 3 q11EdgeS003G006082E2LogP3 q11EdgeS003G006082E2LogP4 q11EdgeS003G006082E2LogP3_exact hBridge19
theorem q11EdgeS003G006082E2LogP5_exact : (q11EdgeS003G006082E2LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G006082E2LogP5 := by
  have hBridge1 : q11EdgeS003G006082E2LogP5 = N3.frac (640363393673981218148896664646538125865171511320192951764465445591759813518893540572458075445995136401249) (767648285744838334660247862779192959380643704059879500305337055850536545941237941154901755258256321804969969500001) := rfl
  have hBridge2 : q11EdgeS003G006082E2LogP4 = N3.frac (700069565968643401146780841417793425010191621281125384150670514594491581451779504001) (12827139785235613690000340275103617066203465796849848824437231541467135813386969555975600001) := rfl
  have hBridge3 : q11EdgeS003G006082E2LogY = N3.frac (-30244238193) (244633668751) := rfl
  have hInt4 : (244633668751 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (244633668751 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (59845631886573993900001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-30244238193 : Int) * (-30244238193 : Int) * (59845631886573993900001 : Int) = (914713943874919905249 : Int) * 244633668751 * 244633668751 := rfl
  have hBridge8 : (q11EdgeS003G006082E2LogY * q11EdgeS003G006082E2LogY) = N3.frac (914713943874919905249) (59845631886573993900001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G006082E2LogY ^ 2) = (q11EdgeS003G006082E2LogY * q11EdgeS003G006082E2LogY) := pow_two q11EdgeS003G006082E2LogY
  have hBridge10 : (q11EdgeS003G006082E2LogY ^ 2) = N3.frac (914713943874919905249) (59845631886573993900001) := hBridge9.trans hBridge8
  have hInt11 : (12827139785235613690000340275103617066203465796849848824437231541467135813386969555975600001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (59845631886573993900001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (767648285744838334660247862779192959380643704059879500305337055850536545941237941154901755258256321804969969500001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (700069565968643401146780841417793425010191621281125384150670514594491581451779504001 : Int) * (914713943874919905249 : Int) * (767648285744838334660247862779192959380643704059879500305337055850536545941237941154901755258256321804969969500001 : Int) = (640363393673981218148896664646538125865171511320192951764465445591759813518893540572458075445995136401249 : Int) * 12827139785235613690000340275103617066203465796849848824437231541467135813386969555975600001 * 59845631886573993900001 := rfl
  have hBridge15 : (q11EdgeS003G006082E2LogP4 * (q11EdgeS003G006082E2LogY ^ 2)) = N3.frac (640363393673981218148896664646538125865171511320192951764465445591759813518893540572458075445995136401249) (767648285744838334660247862779192959380643704059879500305337055850536545941237941154901755258256321804969969500001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (767648285744838334660247862779192959380643704059879500305337055850536545941237941154901755258256321804969969500001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (767648285744838334660247862779192959380643704059879500305337055850536545941237941154901755258256321804969969500001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (640363393673981218148896664646538125865171511320192951764465445591759813518893540572458075445995136401249 : Int) * 767648285744838334660247862779192959380643704059879500305337055850536545941237941154901755258256321804969969500001 = (640363393673981218148896664646538125865171511320192951764465445591759813518893540572458075445995136401249 : Int) * 767648285744838334660247862779192959380643704059879500305337055850536545941237941154901755258256321804969969500001 := rfl
  have hBridge19 : (q11EdgeS003G006082E2LogP4 * (q11EdgeS003G006082E2LogY ^ 2)) = q11EdgeS003G006082E2LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G006082E2LogY ^ 2) 4 q11EdgeS003G006082E2LogP4 q11EdgeS003G006082E2LogP5 q11EdgeS003G006082E2LogP4_exact hBridge19
theorem q11EdgeS003G006082E2LogP6_exact : (q11EdgeS003G006082E2LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G006082E2LogP6 := by
  have hBridge1 : q11EdgeS003G006082E2LogP6 = N3.frac (585749325340655296279088162597821859416402584648784725262680343282654322355088876273379849182370851364644261071502605925256001) (45940396727045161734022230282268708431314907720361288733953982757200604250991725839645971022898286497531274835089455331129877593963400001) := rfl
  have hBridge2 : q11EdgeS003G006082E2LogP5 = N3.frac (640363393673981218148896664646538125865171511320192951764465445591759813518893540572458075445995136401249) (767648285744838334660247862779192959380643704059879500305337055850536545941237941154901755258256321804969969500001) := rfl
  have hBridge3 : q11EdgeS003G006082E2LogY = N3.frac (-30244238193) (244633668751) := rfl
  have hInt4 : (244633668751 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (244633668751 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (59845631886573993900001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-30244238193 : Int) * (-30244238193 : Int) * (59845631886573993900001 : Int) = (914713943874919905249 : Int) * 244633668751 * 244633668751 := rfl
  have hBridge8 : (q11EdgeS003G006082E2LogY * q11EdgeS003G006082E2LogY) = N3.frac (914713943874919905249) (59845631886573993900001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G006082E2LogY ^ 2) = (q11EdgeS003G006082E2LogY * q11EdgeS003G006082E2LogY) := pow_two q11EdgeS003G006082E2LogY
  have hBridge10 : (q11EdgeS003G006082E2LogY ^ 2) = N3.frac (914713943874919905249) (59845631886573993900001) := hBridge9.trans hBridge8
  have hInt11 : (767648285744838334660247862779192959380643704059879500305337055850536545941237941154901755258256321804969969500001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (59845631886573993900001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (45940396727045161734022230282268708431314907720361288733953982757200604250991725839645971022898286497531274835089455331129877593963400001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (640363393673981218148896664646538125865171511320192951764465445591759813518893540572458075445995136401249 : Int) * (914713943874919905249 : Int) * (45940396727045161734022230282268708431314907720361288733953982757200604250991725839645971022898286497531274835089455331129877593963400001 : Int) = (585749325340655296279088162597821859416402584648784725262680343282654322355088876273379849182370851364644261071502605925256001 : Int) * 767648285744838334660247862779192959380643704059879500305337055850536545941237941154901755258256321804969969500001 * 59845631886573993900001 := rfl
  have hBridge15 : (q11EdgeS003G006082E2LogP5 * (q11EdgeS003G006082E2LogY ^ 2)) = N3.frac (585749325340655296279088162597821859416402584648784725262680343282654322355088876273379849182370851364644261071502605925256001) (45940396727045161734022230282268708431314907720361288733953982757200604250991725839645971022898286497531274835089455331129877593963400001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (45940396727045161734022230282268708431314907720361288733953982757200604250991725839645971022898286497531274835089455331129877593963400001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (45940396727045161734022230282268708431314907720361288733953982757200604250991725839645971022898286497531274835089455331129877593963400001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (585749325340655296279088162597821859416402584648784725262680343282654322355088876273379849182370851364644261071502605925256001 : Int) * 45940396727045161734022230282268708431314907720361288733953982757200604250991725839645971022898286497531274835089455331129877593963400001 = (585749325340655296279088162597821859416402584648784725262680343282654322355088876273379849182370851364644261071502605925256001 : Int) * 45940396727045161734022230282268708431314907720361288733953982757200604250991725839645971022898286497531274835089455331129877593963400001 := rfl
  have hBridge19 : (q11EdgeS003G006082E2LogP5 * (q11EdgeS003G006082E2LogY ^ 2)) = q11EdgeS003G006082E2LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G006082E2LogY ^ 2) 5 q11EdgeS003G006082E2LogP5 q11EdgeS003G006082E2LogP6 q11EdgeS003G006082E2LogP5_exact hBridge19
def q11EdgeS003G006082E2LogPositive : QI := ⟨((-898755788273 : Rat) / 549755813888), ((-224688947067 : Rat) / 137438953472)⟩
theorem q11EdgeS003G006082E2LogPositive_exact : logPos q11EdgeS003G006082E2LogArgument q11EdgeS003G006082E2LogK = q11EdgeS003G006082E2LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G006082E2LogArgument q11EdgeS003G006082E2LogK q11EdgeS003G006082E2LogDown q11EdgeS003G006082E2LogUp q11EdgeS003G006082E2LogY q11EdgeS003G006082E2LogH0 q11EdgeS003G006082E2LogP6 q11EdgeS003G006082E2LogPositive
    q11EdgeS003G006082E2LogDown_exact q11EdgeS003G006082E2LogUp_exact q11EdgeS003G006082E2LogY_exact q11EdgeS003G006082E2LogH0_exact q11EdgeS003G006082E2LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G006082E2LogDown = N3.frac (107194715279) (137438953472) := rfl
  have hBridge5 : q11EdgeS003G006082E2LogUp = N3.frac (857557722233) (1099511627776) := rfl
  have hBridge6 : q11EdgeS003G006082E2LogY = N3.frac (-30244238193) (244633668751) := rfl
  have hBridge7 : q11EdgeS003G006082E2LogH0 = N3.frac (297064307471197138825311164854094465875935873958573647801846696498622169641945978660962996664484992810740317073566092) (295544590011762758844195427169989289361547826063053607617554766502456570187376607344637175774428683894913438257500385) := rfl
  have hBridge8 : q11EdgeS003G006082E2LogP6 = N3.frac (585749325340655296279088162597821859416402584648784725262680343282654322355088876273379849182370851364644261071502605925256001) (45940396727045161734022230282268708431314907720361288733953982757200604250991725839645971022898286497531274835089455331129877593963400001) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (137438953472 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 137438953471 rfl
  have hInt11 : (0 : Int) * 137438953472 < (107194715279 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 107194715278 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G006082E2LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (244633668751 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 244633668750 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-30244238193 : Int) * 1 < (0 : Int) * 244633668751 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 30244238192 rfl
  have hBridge16 : q11EdgeS003G006082E2LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS003G006082E2LogY) = N3.frac (30244238193) (244633668751) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-30244238193) (244633668751))
  have hInt18 : (244633668751 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (295544590011762758844195427169989289361547826063053607617554766502456570187376607344637175774428683894913438257500385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (72300157334087673940688799749412105181890779157753220685468423041163111418982270962834164554681748552221142548503839825344969135 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-30244238193 : Int) * (297064307471197138825311164854094465875935873958573647801846696498622169641945978660962996664484992810740317073566092 : Int) * (72300157334087673940688799749412105181890779157753220685468423041163111418982270962834164554681748552221142548503839825344969135 : Int) = (-8984483673797475753492799087189523117274914958796727218651942354174507994961467702660660061879748626241922718241277590376151756 : Int) * 244633668751 * 295544590011762758844195427169989289361547826063053607617554766502456570187376607344637175774428683894913438257500385 := rfl
  have hBridge22 : (q11EdgeS003G006082E2LogY * q11EdgeS003G006082E2LogH0) = N3.frac (-8984483673797475753492799087189523117274914958796727218651942354174507994961467702660660061879748626241922718241277590376151756) (72300157334087673940688799749412105181890779157753220685468423041163111418982270962834164554681748552221142548503839825344969135) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (72300157334087673940688799749412105181890779157753220685468423041163111418982270962834164554681748552221142548503839825344969135 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (72300157334087673940688799749412105181890779157753220685468423041163111418982270962834164554681748552221142548503839825344969135 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-8984483673797475753492799087189523117274914958796727218651942354174507994961467702660660061879748626241922718241277590376151756 : Int) * (72300157334087673940688799749412105181890779157753220685468423041163111418982270962834164554681748552221142548503839825344969135 : Int) = (-17968967347594951506985598174379046234549829917593454437303884708349015989922935405321320123759497252483845436482555180752303512 : Int) * 1 * 72300157334087673940688799749412105181890779157753220685468423041163111418982270962834164554681748552221142548503839825344969135 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS003G006082E2LogY * q11EdgeS003G006082E2LogH0)) = N3.frac (-17968967347594951506985598174379046234549829917593454437303884708349015989922935405321320123759497252483845436482555180752303512) (72300157334087673940688799749412105181890779157753220685468423041163111418982270962834164554681748552221142548503839825344969135) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (244633668751 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (45940396727045161734022230282268708431314907720361288733953982757200604250991725839645971022898286497531274835089455331129877593963400001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11238567795213490658658015049742764447158891970630996046185566784302178280394152322297759818327444055002561867270015966928637493880819273062347068751 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (30244238193 : Int) * (585749325340655296279088162597821859416402584648784725262680343282654322355088876273379849182370851364644261071502605925256001 : Int) * (11238567795213490658658015049742764447158891970630996046185566784302178280394152322297759818327444055002561867270015966928637493880819273062347068751 : Int) = (17715542116991829647371728994455237979171839741298690478824568795859604850588312699696806343838040325132500130557002218023655648746646193 : Int) * 244633668751 * 45940396727045161734022230282268708431314907720361288733953982757200604250991725839645971022898286497531274835089455331129877593963400001 := rfl
  have hBridge32 : ((-q11EdgeS003G006082E2LogY) * q11EdgeS003G006082E2LogP6) = N3.frac (17715542116991829647371728994455237979171839741298690478824568795859604850588312699696806343838040325132500130557002218023655648746646193) (11238567795213490658658015049742764447158891970630996046185566784302178280394152322297759818327444055002561867270015966928637493880819273062347068751) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (244633668751 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (244633668751 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (59845631886573993900001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-30244238193 : Int) * (-30244238193 : Int) * (59845631886573993900001 : Int) = (914713943874919905249 : Int) * 244633668751 * 244633668751 := rfl
  have hBridge37 : (q11EdgeS003G006082E2LogY * q11EdgeS003G006082E2LogY) = N3.frac (914713943874919905249) (59845631886573993900001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS003G006082E2LogY ^ 2) = (q11EdgeS003G006082E2LogY * q11EdgeS003G006082E2LogY) := pow_two q11EdgeS003G006082E2LogY
  have hBridge39 : (q11EdgeS003G006082E2LogY ^ 2) = N3.frac (914713943874919905249) (59845631886573993900001) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (59845631886573993900001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (59845631886573993900001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 59845631886573993900001 - (914713943874919905249 : Int) * 1) * (59845631886573993900001 : Int) = (58930917942699073994752 : Int) * 1 * 59845631886573993900001 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS003G006082E2LogY ^ 2)) = N3.frac (58930917942699073994752) (59845631886573993900001) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (11238567795213490658658015049742764447158891970630996046185566784302178280394152322297759818327444055002561867270015966928637493880819273062347068751 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (59845631886573993900001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (11066791270387930785041875880192716629534452436064959241184210379346778331119966670378387237637216801545369731085169262917434299129150071999144394752 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (58930917942699073994752 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (17715542116991829647371728994455237979171839741298690478824568795859604850588312699696806343838040325132500130557002218023655648746646193 : Int) * 59845631886573993900001 * (11066791270387930785041875880192716629534452436064959241184210379346778331119966670378387237637216801545369731085169262917434299129150071999144394752 : Int) = (17715542116991829647371728994455237979171839741298690478824568795859604850588312699696806343838040325132500130557002218023655648746646193 : Int) * 11238567795213490658658015049742764447158891970630996046185566784302178280394152322297759818327444055002561867270015966928637493880819273062347068751 * (58930917942699073994752 : Int) := rfl
  have hBridge50 : (((-q11EdgeS003G006082E2LogY) * q11EdgeS003G006082E2LogP6) / ((1 : Rat) - (q11EdgeS003G006082E2LogY ^ 2))) = N3.frac (17715542116991829647371728994455237979171839741298690478824568795859604850588312699696806343838040325132500130557002218023655648746646193) (11066791270387930785041875880192716629534452436064959241184210379346778331119966670378387237637216801545369731085169262917434299129150071999144394752) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (11066791270387930785041875880192716629534452436064959241184210379346778331119966670378387237637216801545369731085169262917434299129150071999144394752 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (5533395635193965392520937940096358314767226218032479620592105189673389165559983335189193618818608400772684865542584631458717149564575035999572197376 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (17715542116991829647371728994455237979171839741298690478824568795859604850588312699696806343838040325132500130557002218023655648746646193 : Int) * (5533395635193965392520937940096358314767226218032479620592105189673389165559983335189193618818608400772684865542584631458717149564575035999572197376 : Int) = (17715542116991829647371728994455237979171839741298690478824568795859604850588312699696806343838040325132500130557002218023655648746646193 : Int) * 1 * 11066791270387930785041875880192716629534452436064959241184210379346778331119966670378387237637216801545369731085169262917434299129150071999144394752 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS003G006082E2LogY) * q11EdgeS003G006082E2LogP6) / ((1 : Rat) - (q11EdgeS003G006082E2LogY ^ 2)))) = N3.frac (17715542116991829647371728994455237979171839741298690478824568795859604850588312699696806343838040325132500130557002218023655648746646193) (5533395635193965392520937940096358314767226218032479620592105189673389165559983335189193618818608400772684865542584631458717149564575035999572197376) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (-2 : Rat) = N3.frac (-2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (-2 : Int)
  have hBridge61 : (q11EdgeS003G006082E2LogK : Rat) = (-2 : Rat) := by simp only [q11EdgeS003G006082E2LogK, Int.cast_ofNat, Int.cast_neg]
  have hBridge62 : (q11EdgeS003G006082E2LogK : Rat) = N3.frac (-2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (-2 : Int) * 1 < (0 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1 rfl
  have hBridge66 : (q11EdgeS003G006082E2LogK : Rat) < (0 : Rat) := by simpa only [hBridge62, hBridge1] using N3.lt hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((857557722233 : Int) * 137438953472 - (107194715279 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 137438953472 := rfl
  have hBridge71 : (q11EdgeS003G006082E2LogUp - q11EdgeS003G006082E2LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (857557722232 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (107194715279 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 137438953472 * (857557722232 : Int) = (1 : Int) * 1099511627776 * (107194715279 : Int) := rfl
  have hBridge77 : ((q11EdgeS003G006082E2LogUp - q11EdgeS003G006082E2LogDown) / q11EdgeS003G006082E2LogDown) = N3.frac (1) (857557722232) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (72300157334087673940688799749412105181890779157753220685468423041163111418982270962834164554681748552221142548503839825344969135 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (5533395635193965392520937940096358314767226218032479620592105189673389165559983335189193618818608400772684865542584631458717149564575035999572197376 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (2130357319549676676120561106937097951185382093942504653927960498024254828740593584047839543245164234297483673233895083111606102582361388859835295989760 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-17968967347594951506985598174379046234549829917593454437303884708349015989922935405321320123759497252483845436482555180752303512 : Int) * 5533395635193965392520937940096358314767226218032479620592105189673389165559983335189193618818608400772684865542584631458717149564575035999572197376 - (17715542116991829647371728994455237979171839741298690478824568795859604850588312699696806343838040325132500130557002218023655648746646193 : Int) * 72300157334087673940688799749412105181890779157753220685468423041163111418982270962834164554681748552221142548503839825344969135) * (2130357319549676676120561106937097951185382093942504653927960498024254828740593584047839543245164234297483673233895083111606102582361388859835295989760 : Int) = (-529463870144899041763486343554104478163853041787974627661382612147006354291519947032216988682787394775563000460554853877779126365398706695147358368817 : Int) * 72300157334087673940688799749412105181890779157753220685468423041163111418982270962834164554681748552221142548503839825344969135 * 5533395635193965392520937940096358314767226218032479620592105189673389165559983335189193618818608400772684865542584631458717149564575035999572197376 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS003G006082E2LogY * q11EdgeS003G006082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS003G006082E2LogY) * q11EdgeS003G006082E2LogP6) / ((1 : Rat) - (q11EdgeS003G006082E2LogY ^ 2))))) = N3.frac (-529463870144899041763486343554104478163853041787974627661382612147006354291519947032216988682787394775563000460554853877779126365398706695147358368817) (2130357319549676676120561106937097951185382093942504653927960498024254828740593584047839543245164234297483673233895083111606102582361388859835295989760) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (-2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (-346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS003G006082E2LogK : Rat) * L2.hi) = N3.frac (-346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (2130357319549676676120561106937097951185382093942504653927960498024254828740593584047839543245164234297483673233895083111606102582361388859835295989760 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (203166706042258899318748579686841769331491670030832734482570695688653452753123625187667803120151923589466445277585514365349397905574931035979776000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-529463870144899041763486343554104478163853041787974627661382612147006354291519947032216988682787394775563000460554853877779126365398706695147358368817 : Int) * 250000000000000000000 + (-346573590279972654709 : Int) * 2130357319549676676120561106937097951185382093942504653927960498024254828740593584047839543245164234297483673233895083111606102582361388859835295989760) * (203166706042258899318748579686841769331491670030832734482570695688653452753123625187667803120151923589466445277585514365349397905574931035979776000000000000000000000 : Int) = (-332142468395910333120847368221352669186691603674354960119042503428651396453200934519385096075233542820886777579178777214302357760759539244474282565763978180371051361 : Int) * 2130357319549676676120561106937097951185382093942504653927960498024254828740593584047839543245164234297483673233895083111606102582361388859835295989760 * 250000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS003G006082E2LogY * q11EdgeS003G006082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS003G006082E2LogY) * q11EdgeS003G006082E2LogP6) / ((1 : Rat) - (q11EdgeS003G006082E2LogY ^ 2))))) + ((q11EdgeS003G006082E2LogK : Rat) * L2.hi)) = N3.frac (-332142468395910333120847368221352669186691603674354960119042503428651396453200934519385096075233542820886777579178777214302357760759539244474282565763978180371051361) (203166706042258899318748579686841769331491670030832734482570695688653452753123625187667803120151923589466445277585514365349397905574931035979776000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (72300157334087673940688799749412105181890779157753220685468423041163111418982270962834164554681748552221142548503839825344969135 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (5533395635193965392520937940096358314767226218032479620592105189673389165559983335189193618818608400772684865542584631458717149564575035999572197376 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (2130357319549676676120561106937097951185382093942504653927960498024254828740593584047839543245164234297483673233895083111606102582361388859835295989760 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-17968967347594951506985598174379046234549829917593454437303884708349015989922935405321320123759497252483845436482555180752303512 : Int) * 5533395635193965392520937940096358314767226218032479620592105189673389165559983335189193618818608400772684865542584631458717149564575035999572197376 + (17715542116991829647371728994455237979171839741298690478824568795859604850588312699696806343838040325132500130557002218023655648746646193 : Int) * 72300157334087673940688799749412105181890779157753220685468423041163111418982270962834164554681748552221142548503839825344969135) * (2130357319549676676120561106937097951185382093942504653927960498024254828740593584047839543245164234297483673233895083111606102582361388859835295989760 : Int) = (-529463870131258074333402634725628246838122508544012311060582620478311436318708051297263987904020853890807709410202828777250234657520491845612440800207 : Int) * 72300157334087673940688799749412105181890779157753220685468423041163111418982270962834164554681748552221142548503839825344969135 * 5533395635193965392520937940096358314767226218032479620592105189673389165559983335189193618818608400772684865542584631458717149564575035999572197376 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS003G006082E2LogY * q11EdgeS003G006082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS003G006082E2LogY) * q11EdgeS003G006082E2LogP6) / ((1 : Rat) - (q11EdgeS003G006082E2LogY ^ 2))))) = N3.frac (-529463870131258074333402634725628246838122508544012311060582620478311436318708051297263987904020853890807709410202828777250234657520491845612440800207) (2130357319549676676120561106937097951185382093942504653927960498024254828740593584047839543245164234297483673233895083111606102582361388859835295989760) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (2130357319549676676120561106937097951185382093942504653927960498024254828740593584047839543245164234297483673233895083111606102582361388859835295989760 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (857557722232 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (2130357319549676676120561106937097951185382093942504653927960498024254828740593584047839543245164234297483673233895083111606102582361388859835295989760 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-529463870131258074333402634725628246838122508544012311060582620478311436318708051297263987904020853890807709410202828777250234657520491845612440800207 : Int) * 857557722232 + (1 : Int) * 2130357319549676676120561106937097951185382093942504653927960498024254828740593584047839543245164234297483673233895083111606102582361388859835295989760) * (2130357319549676676120561106937097951185382093942504653927960498024254828740593584047839543245164234297483673233895083111606102582361388859835295989760 : Int) = (-529463870128773859843438145881052488129024764648150446837170552416849375683488143894494923844907388544936985300443747534005609971278259890788805528527 : Int) * 2130357319549676676120561106937097951185382093942504653927960498024254828740593584047839543245164234297483673233895083111606102582361388859835295989760 * 857557722232 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS003G006082E2LogY * q11EdgeS003G006082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS003G006082E2LogY) * q11EdgeS003G006082E2LogP6) / ((1 : Rat) - (q11EdgeS003G006082E2LogY ^ 2))))) + ((q11EdgeS003G006082E2LogUp - q11EdgeS003G006082E2LogDown) / q11EdgeS003G006082E2LogDown)) = N3.frac (-529463870128773859843438145881052488129024764648150446837170552416849375683488143894494923844907388544936985300443747534005609971278259890788805528527) (2130357319549676676120561106937097951185382093942504653927960498024254828740593584047839543245164234297483673233895083111606102582361388859835295989760) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (-2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (-693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS003G006082E2LogK : Rat) * L2.lo) = N3.frac (-693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (2130357319549676676120561106937097951185382093942504653927960498024254828740593584047839543245164234297483673233895083111606102582361388859835295989760 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (203166706042258899318748579686841769331491670030832734482570695688653452753123625187667803120151923589466445277585514365349397905574931035979776000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-529463870128773859843438145881052488129024764648150446837170552416849375683488143894494923844907388544936985300443747534005609971278259890788805528527 : Int) * 500000000000000000000 + (-693147180559945309417 : Int) * 2130357319549676676120561106937097951185382093942504653927960498024254828740593584047839543245164234297483673233895083111606102582361388859835295989760) * (203166706042258899318748579686841769331491670030832734482570695688653452753123625187667803120151923589466445277585514365349397905574931035979776000000000000000000000 : Int) = (-332142468394372515935988196133478128534696002081938351620795087512395255943034029675695122769020050103265766393856832518603764264380808759456337748654419809998310559 : Int) * 2130357319549676676120561106937097951185382093942504653927960498024254828740593584047839543245164234297483673233895083111606102582361388859835295989760 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS003G006082E2LogY * q11EdgeS003G006082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS003G006082E2LogY) * q11EdgeS003G006082E2LogP6) / ((1 : Rat) - (q11EdgeS003G006082E2LogY ^ 2))))) + ((q11EdgeS003G006082E2LogUp - q11EdgeS003G006082E2LogDown) / q11EdgeS003G006082E2LogDown)) + ((q11EdgeS003G006082E2LogK : Rat) * L2.lo)) = N3.frac (-332142468394372515935988196133478128534696002081938351620795087512395255943034029675695122769020050103265766393856832518603764264380808759456337748654419809998310559) (203166706042258899318748579686841769331491670030832734482570695688653452753123625187667803120151923589466445277585514365349397905574931035979776000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (203166706042258899318748579686841769331491670030832734482570695688653452753123625187667803120151923589466445277585514365349397905574931035979776000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (-1797511576546 : Int) * 203166706042258899318748579686841769331491670030832734482570695688653452753123625187667803120151923589466445277585514365349397905574931035979776000000000000000000000 ≤ (-332142468395910333120847368221352669186691603674354960119042503428651396453200934519385096075233542820886777579178777214302357760759539244474282565763978180371051361 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 152532222501148895188132584671941090886684161681883086844915031399099118110052691154440407987737702001056462980682693614437356207560570279004277874878786398389796864 rfl
  have hInt115 : (-332142468395910333120847368221352669186691603674354960119042503428651396453200934519385096075233542820886777579178777214302357760759539244474282565763978180371051361 : Int) * 1099511627776 < ((-1797511576546 : Int)+1) * 203166706042258899318748579686841769331491670030832734482570695688653452753123625187667803120151923589466445277585514365349397905574931035979776000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 50634483541110004130615995014900678444807508348949647637655664289554334643070934033227395132414221588409982296902820750912041698014360756975498125121213601610203135 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS003G006082E2LogY * q11EdgeS003G006082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS003G006082E2LogY) * q11EdgeS003G006082E2LogP6) / ((1 : Rat) - (q11EdgeS003G006082E2LogY ^ 2))))) + ((q11EdgeS003G006082E2LogK : Rat) * L2.hi))) = N3.frac (-1797511576546) 1099511627776 := root129_rdn_cert (-1797511576546 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (203166706042258899318748579686841769331491670030832734482570695688653452753123625187667803120151923589466445277585514365349397905574931035979776000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((-1797511576536 : Int)-1) * 203166706042258899318748579686841769331491670030832734482570695688653452753123625187667803120151923589466445277585514365349397905574931035979776000000000000000000000 < (-332142468394372515935988196133478128534696002081938351620795087512395255943034029675695122769020050103265766393856832518603764264380808759456337748654419809998310559 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 14879744267233004982036071834333416573622038849719593770258322290206665461201456670216052832170316328293066463822585003397892023860677385459433011896917463941513215 rfl
  have hInt119 : (-332142468394372515935988196133478128534696002081938351620795087512395255943034029675695122769020050103265766393856832518603764264380808759456337748654419809998310559 : Int) * 1099511627776 ≤ (-1797511576536 : Int) * 203166706042258899318748579686841769331491670030832734482570695688653452753123625187667803120151923589466445277585514365349397905574931035979776000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 188286961775025894336712507852508352757869631181113140712312373398446787291922168517451750287981607261173378813762929361951505881714253650520342988103082536058486784 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS003G006082E2LogY * q11EdgeS003G006082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS003G006082E2LogY) * q11EdgeS003G006082E2LogP6) / ((1 : Rat) - (q11EdgeS003G006082E2LogY ^ 2))))) + ((q11EdgeS003G006082E2LogUp - q11EdgeS003G006082E2LogDown) / q11EdgeS003G006082E2LogDown)) + ((q11EdgeS003G006082E2LogK : Rat) * L2.lo))) = N3.frac (-1797511576536) 1099511627776 := root129_rup_cert (-1797511576536 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS003G006082E2LogPositive.lo = N3.frac (-898755788273) (549755813888) := rfl
  have hBridge122 : q11EdgeS003G006082E2LogPositive.hi = N3.frac (-224688947067) (137438953472) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (-1797511576546 : Int) * 549755813888 = (-898755788273 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS003G006082E2LogY * q11EdgeS003G006082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS003G006082E2LogY) * q11EdgeS003G006082E2LogP6) / ((1 : Rat) - (q11EdgeS003G006082E2LogY ^ 2))))) + ((q11EdgeS003G006082E2LogK : Rat) * L2.hi))) = q11EdgeS003G006082E2LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (-1797511576536 : Int) * 137438953472 = (-224688947067 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS003G006082E2LogY * q11EdgeS003G006082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS003G006082E2LogY) * q11EdgeS003G006082E2LogP6) / ((1 : Rat) - (q11EdgeS003G006082E2LogY ^ 2))))) + ((q11EdgeS003G006082E2LogUp - q11EdgeS003G006082E2LogDown) / q11EdgeS003G006082E2LogDown)) + ((q11EdgeS003G006082E2LogK : Rat) * L2.lo))) = q11EdgeS003G006082E2LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_neg (not_le_of_gt hBridge66), abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS003G006082E2LogValue : QI := ⟨((-898755788273 : Rat) / 549755813888), ((-224688947067 : Rat) / 137438953472)⟩
theorem q11EdgeS003G006082E2LogValue_exact : logI q11EdgeS003G006082E2LogArgument = q11EdgeS003G006082E2LogValue := by
  refine q11LogI082_exact q11EdgeS003G006082E2LogArgument q11EdgeS003G006082E2LogK q11EdgeS003G006082E2LogPositive q11EdgeS003G006082E2LogValue q11EdgeS003G006082E2LogK_exact q11EdgeS003G006082E2LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G006082E2LogArgument = N3.frac (4967444919449578977733800088641943197831041) (25475898858682115980209165386272176025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25475898858682115980209165386272176025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25475898858682115980209165386272176024999999 rfl
  have hInt7 : (0 : Int) * 25475898858682115980209165386272176025000000 < (4967444919449578977733800088641943197831041 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4967444919449578977733800088641943197831040 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G006082E2LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G006082E2LogPositive.lo = N3.frac (-898755788273) (549755813888) := rfl
  have hBridge10 : q11EdgeS003G006082E2LogPositive.hi = N3.frac (-224688947067) (137438953472) := rfl
  have hBridge11 : q11EdgeS003G006082E2LogValue.lo = N3.frac (-898755788273) (549755813888) := rfl
  have hBridge12 : q11EdgeS003G006082E2LogValue.hi = N3.frac (-224688947067) (137438953472) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (-898755788273 : Int) * 549755813888 = (-898755788273 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS003G006082E2LogPositive.lo = q11EdgeS003G006082E2LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (-224688947067 : Int) * 137438953472 = (-224688947067 : Int) * 137438953472 := rfl
  have hBridge20 : q11EdgeS003G006082E2LogPositive.hi = q11EdgeS003G006082E2LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G006082E2AtanMagnitude : Rat := ((1930154623495619796929 : Rat) / 1114427229050000000000)
def q11EdgeS003G006082E2AtanReduced : Rat := ((1114427229050000000000 : Rat) / 1930154623495619796929)
def q11EdgeS003G006082E2AtanRatio : Rat := ((298699834604380203071 : Rat) / 4974736476041239593858)
def q11EdgeS003G006082E2AtanDown : Rat := ((33009179777 : Rat) / 549755813888)
def q11EdgeS003G006082E2AtanUp : Rat := ((66018359555 : Rat) / 1099511627776)
def q11EdgeS003G006082E2AtanIndex : Nat := 2
theorem q11EdgeS003G006082E2AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G006082E2AtanArgument = q11EdgeS003G006082E2AtanMagnitude := by
  have hBridge1 : q11EdgeS003G006082E2AtanArgument = N3.frac (1930154623495619796929) (1114427229050000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1114427229050000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1114427229049999999999 rfl
  have hInt5 : (0 : Int) * 1114427229050000000000 ≤ (1930154623495619796929 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1930154623495619796929 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G006082E2AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G006082E2AtanMagnitude = N3.frac (1930154623495619796929) (1114427229050000000000) := rfl
  have hInt8 : (1114427229050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1114427229050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1930154623495619796929 : Int) * 1114427229050000000000 = (1930154623495619796929 : Int) * 1114427229050000000000 := rfl
  have hBridge11 : q11EdgeS003G006082E2AtanArgument = q11EdgeS003G006082E2AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G006082E2AtanReduced_exact : q11AtanPArg082 q11EdgeS003G006082E2AtanMagnitude = q11EdgeS003G006082E2AtanReduced := by
  have hBridge1 : q11EdgeS003G006082E2AtanMagnitude = N3.frac (1930154623495619796929) (1114427229050000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1114427229050000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1114427229049999999999 rfl
  have hInt5 : (1 : Int) * 1114427229050000000000 < (1930154623495619796929 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 815727394445619796928 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS003G006082E2AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1114427229050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1930154623495619796929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1930154623495619796929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 1114427229050000000000 * (1930154623495619796929 : Int) = (1114427229050000000000 : Int) * 1 * (1930154623495619796929 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS003G006082E2AtanMagnitude) = N3.frac (1114427229050000000000) (1930154623495619796929) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS003G006082E2AtanReduced = N3.frac (1114427229050000000000) (1930154623495619796929) := rfl
  have hInt14 : (1930154623495619796929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1930154623495619796929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1114427229050000000000 : Int) * 1930154623495619796929 = (1114427229050000000000 : Int) * 1930154623495619796929 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS003G006082E2AtanMagnitude) = q11EdgeS003G006082E2AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS003G006082E2AtanIndex_exact : atIdx q11EdgeS003G006082E2AtanReduced = q11EdgeS003G006082E2AtanIndex := by
  have hBridge1 : q11EdgeS003G006082E2AtanReduced = N3.frac (1114427229050000000000) (1930154623495619796929) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (1930154623495619796929 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1930154623495619796928 rfl
  have hInt12 : (1 : Int) * 1930154623495619796929 ≤ (1114427229050000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6985263208904380203071 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS003G006082E2AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt23 : 0 < (1930154623495619796929 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1930154623495619796928 rfl
  have hInt24 : (3 : Int) * 1930154623495619796929 ≤ (1114427229050000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3124953961913140609213 rfl
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS003G006082E2AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := rfl
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (1930154623495619796929 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1930154623495619796928 rfl
  have hInt35 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt36 : (1114427229050000000000 : Int) * 8 < (5 : Int) * 1930154623495619796929 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 735355285078098984644 rfl
  have hBridge37 : q11EdgeS003G006082E2AtanReduced < ((5 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge33] using N3.lt hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_pos hBridge37, q11EdgeS003G006082E2AtanIndex]
theorem q11EdgeS003G006082E2AtanRatio_exact : (q11EdgeS003G006082E2AtanReduced - (q11EdgeS003G006082E2AtanIndex : Rat) / 4) / (1 + q11EdgeS003G006082E2AtanReduced * ((q11EdgeS003G006082E2AtanIndex : Rat) / 4)) = q11EdgeS003G006082E2AtanRatio := by
  have hBridge1 : q11EdgeS003G006082E2AtanReduced = N3.frac (1114427229050000000000) (1930154623495619796929) := rfl
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge3 : (q11EdgeS003G006082E2AtanIndex : Rat) = (2 : Rat) := by simp only [q11EdgeS003G006082E2AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS003G006082E2AtanIndex : Rat) = N3.frac (2) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2 : Int) * 1 * (2 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G006082E2AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (2) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (1930154623495619796929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3860309246991239593858 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((1114427229050000000000 : Int) * 2 - (1 : Int) * 1930154623495619796929) * (3860309246991239593858 : Int) = (298699834604380203071 : Int) * 1930154623495619796929 * 2 := rfl
  have hBridge16 : (q11EdgeS003G006082E2AtanReduced - ((q11EdgeS003G006082E2AtanIndex : Rat) / (4 : Rat))) = N3.frac (298699834604380203071) (3860309246991239593858) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (1930154623495619796929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1930154623495619796929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1114427229050000000000 : Int) * (1 : Int) * (1930154623495619796929 : Int) = (557213614525000000000 : Int) * 1930154623495619796929 * 2 := rfl
  have hBridge22 : (q11EdgeS003G006082E2AtanReduced * ((q11EdgeS003G006082E2AtanIndex : Rat) / (4 : Rat))) = N3.frac (557213614525000000000) (1930154623495619796929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1930154623495619796929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1930154623495619796929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1930154623495619796929 + (557213614525000000000 : Int) * 1) * (1930154623495619796929 : Int) = (2487368238020619796929 : Int) * 1 * 1930154623495619796929 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G006082E2AtanReduced * ((q11EdgeS003G006082E2AtanIndex : Rat) / (4 : Rat)))) = N3.frac (2487368238020619796929) (1930154623495619796929) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (3860309246991239593858 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1930154623495619796929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4974736476041239593858 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2487368238020619796929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (298699834604380203071 : Int) * 1930154623495619796929 * (4974736476041239593858 : Int) = (298699834604380203071 : Int) * 3860309246991239593858 * (2487368238020619796929 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G006082E2AtanReduced - ((q11EdgeS003G006082E2AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G006082E2AtanReduced * ((q11EdgeS003G006082E2AtanIndex : Rat) / (4 : Rat))))) = N3.frac (298699834604380203071) (4974736476041239593858) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G006082E2AtanRatio = N3.frac (298699834604380203071) (4974736476041239593858) := rfl
  have hInt35 : (4974736476041239593858 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (4974736476041239593858 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (298699834604380203071 : Int) * 4974736476041239593858 = (298699834604380203071 : Int) * 4974736476041239593858 := rfl
  have hBridge38 : ((q11EdgeS003G006082E2AtanReduced - ((q11EdgeS003G006082E2AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G006082E2AtanReduced * ((q11EdgeS003G006082E2AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G006082E2AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G006082E2AtanDown_exact : rdn q11EdgeS003G006082E2AtanRatio = q11EdgeS003G006082E2AtanDown := by
  have hBridge1 : q11EdgeS003G006082E2AtanRatio = N3.frac (298699834604380203071) (4974736476041239593858) := rfl
  have hInt2 : 0 < (4974736476041239593858 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (66018359554 : Int) * 4974736476041239593858 ≤ (298699834604380203071 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 594588019006270080764 rfl
  have hInt4 : (298699834604380203071 : Int) * 1099511627776 < ((66018359554 : Int)+1) * 4974736476041239593858 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4380148457034969513093 rfl
  have hBridge5 : (rdn q11EdgeS003G006082E2AtanRatio) = N3.frac (66018359554) 1099511627776 := root129_rdn_cert (66018359554 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G006082E2AtanDown = N3.frac (33009179777) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (66018359554 : Int) * 549755813888 = (33009179777 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G006082E2AtanRatio) = q11EdgeS003G006082E2AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G006082E2AtanUp_exact : rup q11EdgeS003G006082E2AtanRatio = q11EdgeS003G006082E2AtanUp := by
  have hBridge1 : q11EdgeS003G006082E2AtanRatio = N3.frac (298699834604380203071) (4974736476041239593858) := rfl
  have hInt2 : 0 < (4974736476041239593858 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((66018359555 : Int)-1) * 4974736476041239593858 < (298699834604380203071 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 594588019006270080763 rfl
  have hInt4 : (298699834604380203071 : Int) * 1099511627776 ≤ (66018359555 : Int) * 4974736476041239593858 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4380148457034969513094 rfl
  have hBridge5 : (rup q11EdgeS003G006082E2AtanRatio) = N3.frac (66018359555) 1099511627776 := root129_rup_cert (66018359555 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G006082E2AtanUp = N3.frac (66018359555) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (66018359555 : Int) * 1099511627776 = (66018359555 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G006082E2AtanRatio) = q11EdgeS003G006082E2AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G006082E2AtanH0 : Rat := ((1246758720971519969158662210526698938977163768868306657466076641739582334281803694548796097877006700158598293804382922451 : Rat) / (495 * 2 ^ 390))
def q11EdgeS003G006082E2AtanH1 : Rat := ((1373740048753308716930505952610890999558427017452136355376879181724248509255651444224856218080301 : Rat) / (495 * 2 ^ 312))
def q11EdgeS003G006082E2AtanH2 : Rat := ((2726073121954096311056295806478478147297384094338317033130451880050503891 : Rat) / (495 * 2 ^ 234))
def q11EdgeS003G006082E2AtanH3 : Rat := ((9017759061437726634034161481777529373461979500095 : Rat) / (693 * 2 ^ 156))
def q11EdgeS003G006082E2AtanH4 : Rat := ((3314739550394277478514423 : Rat) / (99 * 2 ^ 78))
def q11EdgeS003G006082E2AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G006082E2AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G006082E2AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G006082E2AtanP1 : Rat := ((1089605949550305769729 : Rat) / (1 * 2 ^ 78))
def q11EdgeS003G006082E2AtanP2 : Rat := ((1187241125295423482234321475839027172733441 : Rat) / (1 * 2 ^ 156))
def q11EdgeS003G006082E2AtanP3 : Rat := ((1293624993672693450026434643964643610286639029230131890443807489 : Rat) / (1 * 2 ^ 234))
def q11EdgeS003G006082E2AtanP4 : Rat := ((1409541489592743439885861719029026335577634747684686991187049950476021440655639700481 : Rat) / (1 * 2 ^ 312))
def q11EdgeS003G006082E2AtanP5 : Rat := ((1535844793198253653725654731464597972117784636519811469462158573070450906003413786902185061267087716539649 : Rat) / (1 * 2 ^ 390))
def q11EdgeS003G006082E2AtanP6 : Rat := ((1673465624254676168615701209935906488905990651212599188134685146059250254485150253290553174958445982419016974676413507292485121 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS003G006082E2AtanH6_exact : hsum (-q11EdgeS003G006082E2AtanDown ^ 2) 6 0 = q11EdgeS003G006082E2AtanH6 := by
  have hBridge1 : q11EdgeS003G006082E2AtanDown = N3.frac (33009179777) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (33009179777 : Int) * (33009179777 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1089605949550305769729 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G006082E2AtanDown * q11EdgeS003G006082E2AtanDown) = N3.frac (1089605949550305769729) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G006082E2AtanDown ^ 2) = (q11EdgeS003G006082E2AtanDown * q11EdgeS003G006082E2AtanDown) := pow_two q11EdgeS003G006082E2AtanDown
  have hBridge8 : (q11EdgeS003G006082E2AtanDown ^ 2) = N3.frac (1089605949550305769729) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G006082E2AtanDown ^ 2)) = N3.frac (-1089605949550305769729) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1089605949550305769729) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G006082E2AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G006082E2AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G006082E2AtanH5_exact : hsum (-q11EdgeS003G006082E2AtanDown ^ 2) 5 1 = q11EdgeS003G006082E2AtanH5 := by
  have hBridge1 : q11EdgeS003G006082E2AtanDown = N3.frac (33009179777) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (33009179777 : Int) * (33009179777 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1089605949550305769729 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G006082E2AtanDown * q11EdgeS003G006082E2AtanDown) = N3.frac (1089605949550305769729) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G006082E2AtanDown ^ 2) = (q11EdgeS003G006082E2AtanDown * q11EdgeS003G006082E2AtanDown) := pow_two q11EdgeS003G006082E2AtanDown
  have hBridge8 : (q11EdgeS003G006082E2AtanDown ^ 2) = N3.frac (1089605949550305769729) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G006082E2AtanDown ^ 2)) = N3.frac (-1089605949550305769729) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1089605949550305769729) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G006082E2AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G006082E2AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-1089605949550305769729 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G006082E2AtanDown ^ 2)) * q11EdgeS003G006082E2AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G006082E2AtanDown ^ 2)) * q11EdgeS003G006082E2AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G006082E2AtanDown ^ 2)) * q11EdgeS003G006082E2AtanH6)) = q11EdgeS003G006082E2AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G006082E2AtanDown ^ 2) 5 0 q11EdgeS003G006082E2AtanH6 q11EdgeS003G006082E2AtanH5 q11EdgeS003G006082E2AtanH6_exact hBridge33
private theorem root158SharedFracBridge_203948d4493b2e48 : q11EdgeS003G006082E2AtanH4 = N3.frac (3314739550394277478514423) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS003G006082E2AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G006082E2AtanH4_exact : hsum (-q11EdgeS003G006082E2AtanDown ^ 2) 4 2 = q11EdgeS003G006082E2AtanH4 := by
  have hBridge1 : q11EdgeS003G006082E2AtanDown = N3.frac (33009179777) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (33009179777 : Int) * (33009179777 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1089605949550305769729 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G006082E2AtanDown * q11EdgeS003G006082E2AtanDown) = N3.frac (1089605949550305769729) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G006082E2AtanDown ^ 2) = (q11EdgeS003G006082E2AtanDown * q11EdgeS003G006082E2AtanDown) := pow_two q11EdgeS003G006082E2AtanDown
  have hBridge8 : (q11EdgeS003G006082E2AtanDown ^ 2) = N3.frac (1089605949550305769729) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G006082E2AtanDown ^ 2)) = N3.frac (-1089605949550305769729) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1089605949550305769729) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G006082E2AtanH4 = N3.frac (3314739550394277478514423) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_203948d4493b2e48
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G006082E2AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-1089605949550305769729 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-1089605949550305769729 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G006082E2AtanDown ^ 2)) * q11EdgeS003G006082E2AtanH5) = N3.frac (-1089605949550305769729) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-1089605949550305769729 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3314739550394277478514423 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G006082E2AtanDown ^ 2)) * q11EdgeS003G006082E2AtanH5)) = N3.frac (3314739550394277478514423) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3314739550394277478514423 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3314739550394277478514423 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G006082E2AtanDown ^ 2)) * q11EdgeS003G006082E2AtanH5)) = q11EdgeS003G006082E2AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G006082E2AtanDown ^ 2) 4 1 q11EdgeS003G006082E2AtanH5 q11EdgeS003G006082E2AtanH4 q11EdgeS003G006082E2AtanH5_exact hBridge33
private theorem root158SharedFracBridge_ff1256e1bd760f72 : q11EdgeS003G006082E2AtanH3 = N3.frac (9017759061437726634034161481777529373461979500095) (((693 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS003G006082E2AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G006082E2AtanH3_exact : hsum (-q11EdgeS003G006082E2AtanDown ^ 2) 3 3 = q11EdgeS003G006082E2AtanH3 := by
  have hBridge1 : q11EdgeS003G006082E2AtanDown = N3.frac (33009179777) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (33009179777 : Int) * (33009179777 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1089605949550305769729 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G006082E2AtanDown * q11EdgeS003G006082E2AtanDown) = N3.frac (1089605949550305769729) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G006082E2AtanDown ^ 2) = (q11EdgeS003G006082E2AtanDown * q11EdgeS003G006082E2AtanDown) := pow_two q11EdgeS003G006082E2AtanDown
  have hBridge8 : (q11EdgeS003G006082E2AtanDown ^ 2) = N3.frac (1089605949550305769729) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G006082E2AtanDown ^ 2)) = N3.frac (-1089605949550305769729) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1089605949550305769729) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G006082E2AtanH3 = N3.frac (9017759061437726634034161481777529373461979500095) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_ff1256e1bd760f72
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G006082E2AtanH4 = N3.frac (3314739550394277478514423) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_203948d4493b2e48
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-1089605949550305769729 : Int) * (3314739550394277478514423 : Int) * (((99 * 2 ^ 156 : Nat) : Int) : Int) = (-3611759935319310335876917236353115808443301367 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G006082E2AtanDown ^ 2)) * q11EdgeS003G006082E2AtanH4) = N3.frac (-3611759935319310335876917236353115808443301367) (((99 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 156 : Nat) : Int) + (-3611759935319310335876917236353115808443301367 : Int) * 7) * (((693 * 2 ^ 156 : Nat) : Int) : Int) = (9017759061437726634034161481777529373461979500095 : Int) * 7 * ((99 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G006082E2AtanDown ^ 2)) * q11EdgeS003G006082E2AtanH4)) = N3.frac (9017759061437726634034161481777529373461979500095) (((693 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (9017759061437726634034161481777529373461979500095 : Int) * ((693 * 2 ^ 156 : Nat) : Int) = (9017759061437726634034161481777529373461979500095 : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G006082E2AtanDown ^ 2)) * q11EdgeS003G006082E2AtanH4)) = q11EdgeS003G006082E2AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G006082E2AtanDown ^ 2) 3 2 q11EdgeS003G006082E2AtanH4 q11EdgeS003G006082E2AtanH3 q11EdgeS003G006082E2AtanH4_exact hBridge33
private theorem root158SharedFracBridge_5a253c2cb878ee5f : q11EdgeS003G006082E2AtanH2 = N3.frac (2726073121954096311056295806478478147297384094338317033130451880050503891) (((495 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS003G006082E2AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G006082E2AtanH2_exact : hsum (-q11EdgeS003G006082E2AtanDown ^ 2) 2 4 = q11EdgeS003G006082E2AtanH2 := by
  have hBridge1 : q11EdgeS003G006082E2AtanDown = N3.frac (33009179777) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (33009179777 : Int) * (33009179777 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1089605949550305769729 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G006082E2AtanDown * q11EdgeS003G006082E2AtanDown) = N3.frac (1089605949550305769729) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G006082E2AtanDown ^ 2) = (q11EdgeS003G006082E2AtanDown * q11EdgeS003G006082E2AtanDown) := pow_two q11EdgeS003G006082E2AtanDown
  have hBridge8 : (q11EdgeS003G006082E2AtanDown ^ 2) = N3.frac (1089605949550305769729) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G006082E2AtanDown ^ 2)) = N3.frac (-1089605949550305769729) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1089605949550305769729) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G006082E2AtanH2 = N3.frac (2726073121954096311056295806478478147297384094338317033130451880050503891) (((495 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_5a253c2cb878ee5f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G006082E2AtanH3 = N3.frac (9017759061437726634034161481777529373461979500095) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_ff1256e1bd760f72
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((99 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-1089605949550305769729 : Int) * (9017759061437726634034161481777529373461979500095 : Int) * (((99 * 2 ^ 234 : Nat) : Int) : Int) = (-1403686274993389753573502996644786374651011728231208542781542514803465 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G006082E2AtanDown ^ 2)) * q11EdgeS003G006082E2AtanH3) = N3.frac (-1403686274993389753573502996644786374651011728231208542781542514803465) (((99 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((495 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 234 : Nat) : Int) + (-1403686274993389753573502996644786374651011728231208542781542514803465 : Int) * 5) * (((495 * 2 ^ 234 : Nat) : Int) : Int) = (2726073121954096311056295806478478147297384094338317033130451880050503891 : Int) * 5 * ((99 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G006082E2AtanDown ^ 2)) * q11EdgeS003G006082E2AtanH3)) = N3.frac (2726073121954096311056295806478478147297384094338317033130451880050503891) (((495 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (2726073121954096311056295806478478147297384094338317033130451880050503891 : Int) * ((495 * 2 ^ 234 : Nat) : Int) = (2726073121954096311056295806478478147297384094338317033130451880050503891 : Int) * ((495 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G006082E2AtanDown ^ 2)) * q11EdgeS003G006082E2AtanH3)) = q11EdgeS003G006082E2AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G006082E2AtanDown ^ 2) 2 3 q11EdgeS003G006082E2AtanH3 q11EdgeS003G006082E2AtanH2 q11EdgeS003G006082E2AtanH3_exact hBridge33
private theorem root158SharedFracBridge_936d8fe5608d487d : q11EdgeS003G006082E2AtanH1 = N3.frac (1373740048753308716930505952610890999558427017452136355376879181724248509255651444224856218080301) (((495 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS003G006082E2AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G006082E2AtanH1_exact : hsum (-q11EdgeS003G006082E2AtanDown ^ 2) 1 5 = q11EdgeS003G006082E2AtanH1 := by
  have hBridge1 : q11EdgeS003G006082E2AtanDown = N3.frac (33009179777) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (33009179777 : Int) * (33009179777 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1089605949550305769729 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G006082E2AtanDown * q11EdgeS003G006082E2AtanDown) = N3.frac (1089605949550305769729) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G006082E2AtanDown ^ 2) = (q11EdgeS003G006082E2AtanDown * q11EdgeS003G006082E2AtanDown) := pow_two q11EdgeS003G006082E2AtanDown
  have hBridge8 : (q11EdgeS003G006082E2AtanDown ^ 2) = N3.frac (1089605949550305769729) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G006082E2AtanDown ^ 2)) = N3.frac (-1089605949550305769729) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1089605949550305769729) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G006082E2AtanH1 = N3.frac (1373740048753308716930505952610890999558427017452136355376879181724248509255651444224856218080301) (((495 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_936d8fe5608d487d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G006082E2AtanH2 = N3.frac (2726073121954096311056295806478478147297384094338317033130451880050503891) (((495 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_5a253c2cb878ee5f
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((495 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt22 : (((495 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt23 : (-1089605949550305769729 : Int) * (2726073121954096311056295806478478147297384094338317033130451880050503891 : Int) * (((495 * 2 ^ 312 : Nat) : Int) : Int) = (-2970345492590359613160381443703136806597381723050000253049979567416548376402035282131064515539 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((495 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G006082E2AtanDown ^ 2)) * q11EdgeS003G006082E2AtanH2) = N3.frac (-2970345492590359613160381443703136806597381723050000253049979567416548376402035282131064515539) (((495 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((495 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt27 : (((495 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((495 * 2 ^ 312 : Nat) : Int) + (-2970345492590359613160381443703136806597381723050000253049979567416548376402035282131064515539 : Int) * 3) * (((495 * 2 ^ 312 : Nat) : Int) : Int) = (1373740048753308716930505952610890999558427017452136355376879181724248509255651444224856218080301 : Int) * 3 * ((495 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G006082E2AtanDown ^ 2)) * q11EdgeS003G006082E2AtanH2)) = N3.frac (1373740048753308716930505952610890999558427017452136355376879181724248509255651444224856218080301) (((495 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (1373740048753308716930505952610890999558427017452136355376879181724248509255651444224856218080301 : Int) * ((495 * 2 ^ 312 : Nat) : Int) = (1373740048753308716930505952610890999558427017452136355376879181724248509255651444224856218080301 : Int) * ((495 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G006082E2AtanDown ^ 2)) * q11EdgeS003G006082E2AtanH2)) = q11EdgeS003G006082E2AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G006082E2AtanDown ^ 2) 1 4 q11EdgeS003G006082E2AtanH2 q11EdgeS003G006082E2AtanH1 q11EdgeS003G006082E2AtanH2_exact hBridge33
private theorem root158SharedFracBridge_2997fd6e48b9c7cc : q11EdgeS003G006082E2AtanH0 = N3.frac (1246758720971519969158662210526698938977163768868306657466076641739582334281803694548796097877006700158598293804382922451) (((495 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS003G006082E2AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G006082E2AtanH0_exact : hsum (-q11EdgeS003G006082E2AtanDown ^ 2) 0 6 = q11EdgeS003G006082E2AtanH0 := by
  have hBridge1 : q11EdgeS003G006082E2AtanDown = N3.frac (33009179777) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (33009179777 : Int) * (33009179777 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1089605949550305769729 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G006082E2AtanDown * q11EdgeS003G006082E2AtanDown) = N3.frac (1089605949550305769729) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G006082E2AtanDown ^ 2) = (q11EdgeS003G006082E2AtanDown * q11EdgeS003G006082E2AtanDown) := pow_two q11EdgeS003G006082E2AtanDown
  have hBridge8 : (q11EdgeS003G006082E2AtanDown ^ 2) = N3.frac (1089605949550305769729) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G006082E2AtanDown ^ 2)) = N3.frac (-1089605949550305769729) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1089605949550305769729) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G006082E2AtanH0 = N3.frac (1246758720971519969158662210526698938977163768868306657466076641739582334281803694548796097877006700158598293804382922451) (((495 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_2997fd6e48b9c7cc
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G006082E2AtanH1 = N3.frac (1373740048753308716930505952610890999558427017452136355376879181724248509255651444224856218080301) (((495 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_936d8fe5608d487d
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((495 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt22 : (((495 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt23 : (-1089605949550305769729 : Int) * (1373740048753308716930505952610890999558427017452136355376879181724248509255651444224856218080301 : Int) * (((495 * 2 ^ 390 : Nat) : Int) : Int) = (-1496835330257132286337779845850746367762371220038692974525293306922131439227937620807857077747427342155680928537008429 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((495 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G006082E2AtanDown ^ 2)) * q11EdgeS003G006082E2AtanH1) = N3.frac (-1496835330257132286337779845850746367762371220038692974525293306922131439227937620807857077747427342155680928537008429) (((495 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((495 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt27 : (((495 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((495 * 2 ^ 390 : Nat) : Int) + (-1496835330257132286337779845850746367762371220038692974525293306922131439227937620807857077747427342155680928537008429 : Int) * 1) * (((495 * 2 ^ 390 : Nat) : Int) : Int) = (1246758720971519969158662210526698938977163768868306657466076641739582334281803694548796097877006700158598293804382922451 : Int) * 1 * ((495 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G006082E2AtanDown ^ 2)) * q11EdgeS003G006082E2AtanH1)) = N3.frac (1246758720971519969158662210526698938977163768868306657466076641739582334281803694548796097877006700158598293804382922451) (((495 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (1246758720971519969158662210526698938977163768868306657466076641739582334281803694548796097877006700158598293804382922451 : Int) * ((495 * 2 ^ 390 : Nat) : Int) = (1246758720971519969158662210526698938977163768868306657466076641739582334281803694548796097877006700158598293804382922451 : Int) * ((495 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G006082E2AtanDown ^ 2)) * q11EdgeS003G006082E2AtanH1)) = q11EdgeS003G006082E2AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G006082E2AtanDown ^ 2) 0 5 q11EdgeS003G006082E2AtanH1 q11EdgeS003G006082E2AtanH0 q11EdgeS003G006082E2AtanH1_exact hBridge33
theorem q11EdgeS003G006082E2AtanP0_exact : (q11EdgeS003G006082E2AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G006082E2AtanP0 := by
  have hBridge1 : q11EdgeS003G006082E2AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G006082E2AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_c6290bf43708a6b2 : q11EdgeS003G006082E2AtanP1 = N3.frac (1089605949550305769729) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS003G006082E2AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G006082E2AtanP1_exact : (q11EdgeS003G006082E2AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G006082E2AtanP1 := by
  have hBridge1 : q11EdgeS003G006082E2AtanP1 = N3.frac (1089605949550305769729) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_c6290bf43708a6b2
  have hBridge2 : q11EdgeS003G006082E2AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G006082E2AtanDown = N3.frac (33009179777) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (33009179777 : Int) * (33009179777 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1089605949550305769729 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G006082E2AtanDown * q11EdgeS003G006082E2AtanDown) = N3.frac (1089605949550305769729) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G006082E2AtanDown ^ 2) = (q11EdgeS003G006082E2AtanDown * q11EdgeS003G006082E2AtanDown) := pow_two q11EdgeS003G006082E2AtanDown
  have hBridge10 : (q11EdgeS003G006082E2AtanDown ^ 2) = N3.frac (1089605949550305769729) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (1089605949550305769729 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1089605949550305769729 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G006082E2AtanP0 * (q11EdgeS003G006082E2AtanDown ^ 2)) = N3.frac (1089605949550305769729) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1089605949550305769729 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (1089605949550305769729 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G006082E2AtanP0 * (q11EdgeS003G006082E2AtanDown ^ 2)) = q11EdgeS003G006082E2AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G006082E2AtanDown ^ 2) 0 q11EdgeS003G006082E2AtanP0 q11EdgeS003G006082E2AtanP1 q11EdgeS003G006082E2AtanP0_exact hBridge19
private theorem root158SharedFracBridge_eb8eb5011ecc3013 : q11EdgeS003G006082E2AtanP2 = N3.frac (1187241125295423482234321475839027172733441) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS003G006082E2AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G006082E2AtanP2_exact : (q11EdgeS003G006082E2AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G006082E2AtanP2 := by
  have hBridge1 : q11EdgeS003G006082E2AtanP2 = N3.frac (1187241125295423482234321475839027172733441) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_eb8eb5011ecc3013
  have hBridge2 : q11EdgeS003G006082E2AtanP1 = N3.frac (1089605949550305769729) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_c6290bf43708a6b2
  have hBridge3 : q11EdgeS003G006082E2AtanDown = N3.frac (33009179777) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (33009179777 : Int) * (33009179777 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1089605949550305769729 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G006082E2AtanDown * q11EdgeS003G006082E2AtanDown) = N3.frac (1089605949550305769729) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G006082E2AtanDown ^ 2) = (q11EdgeS003G006082E2AtanDown * q11EdgeS003G006082E2AtanDown) := pow_two q11EdgeS003G006082E2AtanDown
  have hBridge10 : (q11EdgeS003G006082E2AtanDown ^ 2) = N3.frac (1089605949550305769729) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1089605949550305769729 : Int) * (1089605949550305769729 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (1187241125295423482234321475839027172733441 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G006082E2AtanP1 * (q11EdgeS003G006082E2AtanDown ^ 2)) = N3.frac (1187241125295423482234321475839027172733441) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1187241125295423482234321475839027172733441 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (1187241125295423482234321475839027172733441 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G006082E2AtanP1 * (q11EdgeS003G006082E2AtanDown ^ 2)) = q11EdgeS003G006082E2AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G006082E2AtanDown ^ 2) 1 q11EdgeS003G006082E2AtanP1 q11EdgeS003G006082E2AtanP2 q11EdgeS003G006082E2AtanP1_exact hBridge19
private theorem root158SharedFracBridge_8746dad743e29e38 : q11EdgeS003G006082E2AtanP3 = N3.frac (1293624993672693450026434643964643610286639029230131890443807489) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS003G006082E2AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G006082E2AtanP3_exact : (q11EdgeS003G006082E2AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G006082E2AtanP3 := by
  have hBridge1 : q11EdgeS003G006082E2AtanP3 = N3.frac (1293624993672693450026434643964643610286639029230131890443807489) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_8746dad743e29e38
  have hBridge2 : q11EdgeS003G006082E2AtanP2 = N3.frac (1187241125295423482234321475839027172733441) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_eb8eb5011ecc3013
  have hBridge3 : q11EdgeS003G006082E2AtanDown = N3.frac (33009179777) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (33009179777 : Int) * (33009179777 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1089605949550305769729 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G006082E2AtanDown * q11EdgeS003G006082E2AtanDown) = N3.frac (1089605949550305769729) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G006082E2AtanDown ^ 2) = (q11EdgeS003G006082E2AtanDown * q11EdgeS003G006082E2AtanDown) := pow_two q11EdgeS003G006082E2AtanDown
  have hBridge10 : (q11EdgeS003G006082E2AtanDown ^ 2) = N3.frac (1089605949550305769729) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1187241125295423482234321475839027172733441 : Int) * (1089605949550305769729 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (1293624993672693450026434643964643610286639029230131890443807489 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G006082E2AtanP2 * (q11EdgeS003G006082E2AtanDown ^ 2)) = N3.frac (1293624993672693450026434643964643610286639029230131890443807489) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1293624993672693450026434643964643610286639029230131890443807489 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (1293624993672693450026434643964643610286639029230131890443807489 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G006082E2AtanP2 * (q11EdgeS003G006082E2AtanDown ^ 2)) = q11EdgeS003G006082E2AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G006082E2AtanDown ^ 2) 2 q11EdgeS003G006082E2AtanP2 q11EdgeS003G006082E2AtanP3 q11EdgeS003G006082E2AtanP2_exact hBridge19
private theorem root158SharedFracBridge_1849d6fabbf920cf : q11EdgeS003G006082E2AtanP4 = N3.frac (1409541489592743439885861719029026335577634747684686991187049950476021440655639700481) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS003G006082E2AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G006082E2AtanP4_exact : (q11EdgeS003G006082E2AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G006082E2AtanP4 := by
  have hBridge1 : q11EdgeS003G006082E2AtanP4 = N3.frac (1409541489592743439885861719029026335577634747684686991187049950476021440655639700481) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_1849d6fabbf920cf
  have hBridge2 : q11EdgeS003G006082E2AtanP3 = N3.frac (1293624993672693450026434643964643610286639029230131890443807489) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_8746dad743e29e38
  have hBridge3 : q11EdgeS003G006082E2AtanDown = N3.frac (33009179777) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (33009179777 : Int) * (33009179777 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1089605949550305769729 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G006082E2AtanDown * q11EdgeS003G006082E2AtanDown) = N3.frac (1089605949550305769729) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G006082E2AtanDown ^ 2) = (q11EdgeS003G006082E2AtanDown * q11EdgeS003G006082E2AtanDown) := pow_two q11EdgeS003G006082E2AtanDown
  have hBridge10 : (q11EdgeS003G006082E2AtanDown ^ 2) = N3.frac (1089605949550305769729) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1293624993672693450026434643964643610286639029230131890443807489 : Int) * (1089605949550305769729 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (1409541489592743439885861719029026335577634747684686991187049950476021440655639700481 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G006082E2AtanP3 * (q11EdgeS003G006082E2AtanDown ^ 2)) = N3.frac (1409541489592743439885861719029026335577634747684686991187049950476021440655639700481) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1409541489592743439885861719029026335577634747684686991187049950476021440655639700481 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (1409541489592743439885861719029026335577634747684686991187049950476021440655639700481 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G006082E2AtanP3 * (q11EdgeS003G006082E2AtanDown ^ 2)) = q11EdgeS003G006082E2AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G006082E2AtanDown ^ 2) 3 q11EdgeS003G006082E2AtanP3 q11EdgeS003G006082E2AtanP4 q11EdgeS003G006082E2AtanP3_exact hBridge19
private theorem root158SharedFracBridge_c3668c283c665953 : q11EdgeS003G006082E2AtanP5 = N3.frac (1535844793198253653725654731464597972117784636519811469462158573070450906003413786902185061267087716539649) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS003G006082E2AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G006082E2AtanP5_exact : (q11EdgeS003G006082E2AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G006082E2AtanP5 := by
  have hBridge1 : q11EdgeS003G006082E2AtanP5 = N3.frac (1535844793198253653725654731464597972117784636519811469462158573070450906003413786902185061267087716539649) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_c3668c283c665953
  have hBridge2 : q11EdgeS003G006082E2AtanP4 = N3.frac (1409541489592743439885861719029026335577634747684686991187049950476021440655639700481) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_1849d6fabbf920cf
  have hBridge3 : q11EdgeS003G006082E2AtanDown = N3.frac (33009179777) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (33009179777 : Int) * (33009179777 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1089605949550305769729 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G006082E2AtanDown * q11EdgeS003G006082E2AtanDown) = N3.frac (1089605949550305769729) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G006082E2AtanDown ^ 2) = (q11EdgeS003G006082E2AtanDown * q11EdgeS003G006082E2AtanDown) := pow_two q11EdgeS003G006082E2AtanDown
  have hBridge10 : (q11EdgeS003G006082E2AtanDown ^ 2) = N3.frac (1089605949550305769729) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1409541489592743439885861719029026335577634747684686991187049950476021440655639700481 : Int) * (1089605949550305769729 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (1535844793198253653725654731464597972117784636519811469462158573070450906003413786902185061267087716539649 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G006082E2AtanP4 * (q11EdgeS003G006082E2AtanDown ^ 2)) = N3.frac (1535844793198253653725654731464597972117784636519811469462158573070450906003413786902185061267087716539649) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1535844793198253653725654731464597972117784636519811469462158573070450906003413786902185061267087716539649 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (1535844793198253653725654731464597972117784636519811469462158573070450906003413786902185061267087716539649 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G006082E2AtanP4 * (q11EdgeS003G006082E2AtanDown ^ 2)) = q11EdgeS003G006082E2AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G006082E2AtanDown ^ 2) 4 q11EdgeS003G006082E2AtanP4 q11EdgeS003G006082E2AtanP5 q11EdgeS003G006082E2AtanP4_exact hBridge19
private theorem root158SharedFracBridge_62b1de78b675f164 : q11EdgeS003G006082E2AtanP6 = N3.frac (1673465624254676168615701209935906488905990651212599188134685146059250254485150253290553174958445982419016974676413507292485121) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS003G006082E2AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G006082E2AtanP6_exact : (q11EdgeS003G006082E2AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G006082E2AtanP6 := by
  have hBridge1 : q11EdgeS003G006082E2AtanP6 = N3.frac (1673465624254676168615701209935906488905990651212599188134685146059250254485150253290553174958445982419016974676413507292485121) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_62b1de78b675f164
  have hBridge2 : q11EdgeS003G006082E2AtanP5 = N3.frac (1535844793198253653725654731464597972117784636519811469462158573070450906003413786902185061267087716539649) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_c3668c283c665953
  have hBridge3 : q11EdgeS003G006082E2AtanDown = N3.frac (33009179777) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (33009179777 : Int) * (33009179777 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1089605949550305769729 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G006082E2AtanDown * q11EdgeS003G006082E2AtanDown) = N3.frac (1089605949550305769729) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G006082E2AtanDown ^ 2) = (q11EdgeS003G006082E2AtanDown * q11EdgeS003G006082E2AtanDown) := pow_two q11EdgeS003G006082E2AtanDown
  have hBridge10 : (q11EdgeS003G006082E2AtanDown ^ 2) = N3.frac (1089605949550305769729) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1535844793198253653725654731464597972117784636519811469462158573070450906003413786902185061267087716539649 : Int) * (1089605949550305769729 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (1673465624254676168615701209935906488905990651212599188134685146059250254485150253290553174958445982419016974676413507292485121 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G006082E2AtanP5 * (q11EdgeS003G006082E2AtanDown ^ 2)) = N3.frac (1673465624254676168615701209935906488905990651212599188134685146059250254485150253290553174958445982419016974676413507292485121) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1673465624254676168615701209935906488905990651212599188134685146059250254485150253290553174958445982419016974676413507292485121 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (1673465624254676168615701209935906488905990651212599188134685146059250254485150253290553174958445982419016974676413507292485121 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G006082E2AtanP5 * (q11EdgeS003G006082E2AtanDown ^ 2)) = q11EdgeS003G006082E2AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G006082E2AtanDown ^ 2) 5 q11EdgeS003G006082E2AtanP5 q11EdgeS003G006082E2AtanP6 q11EdgeS003G006082E2AtanP5_exact hBridge19
def q11EdgeS003G006082E2AtanSeries : QI := ⟨((161696329601140060514049059228987936530841890347109980296026117820121128668443745622551150889096104697241876899466453989986773465963299557984760448877533329 : Rat) / (6435 * 2 ^ 507)), ((161696329603592318805051715725460850628152450091570205023357491249531207307071850764573913372771998159842123922127352847643383204272708054261319015731881839 : Rat) / (6435 * 2 ^ 507))⟩
def q11EdgeS003G006082E2AtanShifted : QI := ⟨((134639286243209690370034132836741916999215898161935374082958181258964372853068071044760967109187818885878329902024644107244371089024243013390063762483456014092782713366977 : Rat) / (613689422607421875 * 2 ^ 507)), ((26927857248688711189044723350650400768785498049629948611090636365278112269062361892975024117354121390547829732623325954204509519057053443825729859062663786409067209360499 : Rat) / (122737884521484375 * 2 ^ 507))⟩
def q11EdgeS003G006082E2AtanPositive : QI := ⟨((53852600963017821072300730848098896304768606351639326493149675878976272336771558491402089260505418758331483974121418376188310010308641643392126488519001057841368476089229 : Rat) / (122737884521484375 * 2 ^ 507)), ((269263004815322970937978799079966706609126820847529019049602882621382691894871366079376712877025414131508585497184746078122189681117272526272479269728626294579938259965503 : Rat) / (613689422607421875 * 2 ^ 507))⟩
def q11EdgeS003G006082E2AtanValue : QI := ⟨((575691847353 : Rat) / 549755813888), ((287845923677 : Rat) / 274877906944)⟩
private theorem root158SharedFracBridge_7dfaff22f3e10dba : q11EdgeS003G006082E2AtanSeries.lo = N3.frac (161696329601140060514049059228987936530841890347109980296026117820121128668443745622551150889096104697241876899466453989986773465963299557984760448877533329) (((6435 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G006082E2AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_9d3c295ce725153d : q11EdgeS003G006082E2AtanSeries.hi = N3.frac (161696329603592318805051715725460850628152450091570205023357491249531207307071850764573913372771998159842123922127352847643383204272708054261319015731881839) (((6435 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G006082E2AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G006082E2AtanSeries_exact : atser q11EdgeS003G006082E2AtanRatio = q11EdgeS003G006082E2AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G006082E2AtanRatio q11EdgeS003G006082E2AtanDown q11EdgeS003G006082E2AtanUp q11EdgeS003G006082E2AtanH0 q11EdgeS003G006082E2AtanP6 q11EdgeS003G006082E2AtanSeries
    q11EdgeS003G006082E2AtanDown_exact q11EdgeS003G006082E2AtanUp_exact q11EdgeS003G006082E2AtanH0_exact q11EdgeS003G006082E2AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G006082E2AtanDown = N3.frac (33009179777) (549755813888) := rfl
  have hBridge5 : q11EdgeS003G006082E2AtanUp = N3.frac (66018359555) (1099511627776) := rfl
  have hBridge6 : q11EdgeS003G006082E2AtanH0 = N3.frac (1246758720971519969158662210526698938977163768868306657466076641739582334281803694548796097877006700158598293804382922451) (((495 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_2997fd6e48b9c7cc
  have hBridge7 : q11EdgeS003G006082E2AtanP6 = N3.frac (1673465624254676168615701209935906488905990651212599188134685146059250254485150253290553174958445982419016974676413507292485121) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_62b1de78b675f164
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt10 : (0 : Int) * 549755813888 ≤ (33009179777 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 33009179777 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS003G006082E2AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((495 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt14 : (((495 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt15 : (33009179777 : Int) * (1246758720971519969158662210526698938977163768868306657466076641739582334281803694548796097877006700158598293804382922451 : Int) * (((495 * 2 ^ 429 : Nat) : Int) : Int) = (41154482759091482758903776344092027135052351344144810293863683146042295289201368333184005293738202200168705492514341157733708473427 : Int) * 549755813888 * ((495 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G006082E2AtanDown * q11EdgeS003G006082E2AtanH0) = N3.frac (41154482759091482758903776344092027135052351344144810293863683146042295289201368333184005293738202200168705492514341157733708473427) (((495 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (33009179777 : Int) * (1673465624254676168615701209935906488905990651212599188134685146059250254485150253290553174958445982419016974676413507292485121 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (55239727641652137282753246463690755939758701458157989648582067275561294744133325287724955567981477938212712660708389863808741880186598017 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS003G006082E2AtanDown * q11EdgeS003G006082E2AtanP6) = N3.frac (55239727641652137282753246463690755939758701458157989648582067275561294744133325287724955567981477938212712660708389863808741880186598017) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (55239727641652137282753246463690755939758701458157989648582067275561294744133325287724955567981477938212712660708389863808741880186598017 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (55239727641652137282753246463690755939758701458157989648582067275561294744133325287724955567981477938212712660708389863808741880186598017 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS003G006082E2AtanDown * q11EdgeS003G006082E2AtanP6) / (13 : Rat)) = N3.frac (55239727641652137282753246463690755939758701458157989648582067275561294744133325287724955567981477938212712660708389863808741880186598017) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((495 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt32 : ((41154482759091482758903776344092027135052351344144810293863683146042295289201368333184005293738202200168705492514341157733708473427 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (55239727641652137282753246463690755939758701458157989648582067275561294744133325287724955567981477938212712660708389863808741880186598017 : Int) * ((495 * 2 ^ 429 : Nat) : Int)) * (((6435 * 2 ^ 507 : Nat) : Int) : Int) = (161696329601140060514049059228987936530841890347109980296026117820121128668443745622551150889096104697241876899466453989986773465963299557984760448877533329 : Int) * ((495 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS003G006082E2AtanDown * q11EdgeS003G006082E2AtanH0) - ((q11EdgeS003G006082E2AtanDown * q11EdgeS003G006082E2AtanP6) / (13 : Rat))) = N3.frac (161696329601140060514049059228987936530841890347109980296026117820121128668443745622551150889096104697241876899466453989986773465963299557984760448877533329) (((6435 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((495 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt37 : ((41154482759091482758903776344092027135052351344144810293863683146042295289201368333184005293738202200168705492514341157733708473427 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (55239727641652137282753246463690755939758701458157989648582067275561294744133325287724955567981477938212712660708389863808741880186598017 : Int) * ((495 * 2 ^ 429 : Nat) : Int)) * (((6435 * 2 ^ 507 : Nat) : Int) : Int) = (161696329601140115201379424464603846456555889400958360657140561396530880764690348428232947581088139544947889201129612820572307567269264728639221833609570159 : Int) * ((495 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS003G006082E2AtanDown * q11EdgeS003G006082E2AtanH0) + ((q11EdgeS003G006082E2AtanDown * q11EdgeS003G006082E2AtanP6) / (13 : Rat))) = N3.frac (161696329601140115201379424464603846456555889400958360657140561396530880764690348428232947581088139544947889201129612820572307567269264728639221833609570159) (((6435 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((66018359555 : Int) * 549755813888 - (33009179777 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge43 : (q11EdgeS003G006082E2AtanUp - q11EdgeS003G006082E2AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt47 : ((161696329601140115201379424464603846456555889400958360657140561396530880764690348428232947581088139544947889201129612820572307567269264728639221833609570159 : Int) * 1099511627776 + (1 : Int) * ((6435 * 2 ^ 507 : Nat) : Int)) * (((6435 * 2 ^ 507 : Nat) : Int) : Int) = (161696329603592318805051715725460850628152450091570205023357491249531207307071850764573913372771998159842123922127352847643383204272708054261319015731881839 : Int) * ((6435 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS003G006082E2AtanDown * q11EdgeS003G006082E2AtanH0) + ((q11EdgeS003G006082E2AtanDown * q11EdgeS003G006082E2AtanP6) / (13 : Rat))) + (q11EdgeS003G006082E2AtanUp - q11EdgeS003G006082E2AtanDown)) = N3.frac (161696329603592318805051715725460850628152450091570205023357491249531207307071850764573913372771998159842123922127352847643383204272708054261319015731881839) (((6435 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS003G006082E2AtanSeries.lo = N3.frac (161696329601140060514049059228987936530841890347109980296026117820121128668443745622551150889096104697241876899466453989986773465963299557984760448877533329) (((6435 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_7dfaff22f3e10dba
  have hBridge52 : q11EdgeS003G006082E2AtanSeries.hi = N3.frac (161696329603592318805051715725460850628152450091570205023357491249531207307071850764573913372771998159842123922127352847643383204272708054261319015731881839) (((6435 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_9d3c295ce725153d
  have hInt53 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt54 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt55 : (161696329601140060514049059228987936530841890347109980296026117820121128668443745622551150889096104697241876899466453989986773465963299557984760448877533329 : Int) * ((6435 * 2 ^ 507 : Nat) : Int) = (161696329601140060514049059228987936530841890347109980296026117820121128668443745622551150889096104697241876899466453989986773465963299557984760448877533329 : Int) * ((6435 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS003G006082E2AtanDown * q11EdgeS003G006082E2AtanH0) - ((q11EdgeS003G006082E2AtanDown * q11EdgeS003G006082E2AtanP6) / (13 : Rat))) = q11EdgeS003G006082E2AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt58 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt59 : (161696329603592318805051715725460850628152450091570205023357491249531207307071850764573913372771998159842123922127352847643383204272708054261319015731881839 : Int) * ((6435 * 2 ^ 507 : Nat) : Int) = (161696329603592318805051715725460850628152450091570205023357491249531207307071850764573913372771998159842123922127352847643383204272708054261319015731881839 : Int) * ((6435 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS003G006082E2AtanDown * q11EdgeS003G006082E2AtanH0) + ((q11EdgeS003G006082E2AtanDown * q11EdgeS003G006082E2AtanP6) / (13 : Rat))) + (q11EdgeS003G006082E2AtanUp - q11EdgeS003G006082E2AtanDown)) = q11EdgeS003G006082E2AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_34ed42d55a4fd262 : q11EdgeS003G006082E2AtanShifted.lo = N3.frac (134639286243209690370034132836741916999215898161935374082958181258964372853068071044760967109187818885878329902024644107244371089024243013390063762483456014092782713366977) (((613689422607421875 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G006082E2AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_35a95cf8b61b4106 : q11EdgeS003G006082E2AtanShifted.hi = N3.frac (26927857248688711189044723350650400768785498049629948611090636365278112269062361892975024117354121390547829732623325954204509519057053443825729859062663786409067209360499) (((122737884521484375 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G006082E2AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G006082E2AtanShifted_exact : atanS q11EdgeS003G006082E2AtanReduced = q11EdgeS003G006082E2AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G006082E2AtanReduced q11EdgeS003G006082E2AtanRatio q11EdgeS003G006082E2AtanIndex q11EdgeS003G006082E2AtanSeries q11EdgeS003G006082E2AtanShifted
    q11EdgeS003G006082E2AtanIndex_exact q11EdgeS003G006082E2AtanRatio_exact q11EdgeS003G006082E2AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 2).lo = N3.frac (463647609000806116214) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 2).hi = N3.frac (463647609000806116215) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS003G006082E2AtanSeries.lo = N3.frac (161696329601140060514049059228987936530841890347109980296026117820121128668443745622551150889096104697241876899466453989986773465963299557984760448877533329) (((6435 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_7dfaff22f3e10dba
  have hBridge9 : q11EdgeS003G006082E2AtanSeries.hi = N3.frac (161696329603592318805051715725460850628152450091570205023357491249531207307071850764573913372771998159842123922127352847643383204272708054261319015731881839) (((6435 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_9d3c295ce725153d
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt12 : (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt13 : ((463647609000806116214 : Int) * ((6435 * 2 ^ 507 : Nat) : Int) + (161696329601140060514049059228987936530841890347109980296026117820121128668443745622551150889096104697241876899466453989986773465963299557984760448877533329 : Int) * 1000000000000000000000) * (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) = (134639286243209690370034132836741916999215898161935374082958181258964372853068071044760967109187818885878329902024644107244371089024243013390063762483456014092782713366977 : Int) * 1000000000000000000000 * ((6435 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 2).lo + q11EdgeS003G006082E2AtanSeries.lo) = N3.frac (134639286243209690370034132836741916999215898161935374082958181258964372853068071044760967109187818885878329902024644107244371089024243013390063762483456014092782713366977) (((613689422607421875 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt17 : (((122737884521484375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt18 : ((463647609000806116215 : Int) * ((6435 * 2 ^ 507 : Nat) : Int) + (161696329603592318805051715725460850628152450091570205023357491249531207307071850764573913372771998159842123922127352847643383204272708054261319015731881839 : Int) * 1000000000000000000000) * (((122737884521484375 * 2 ^ 507 : Nat) : Int) : Int) = (26927857248688711189044723350650400768785498049629948611090636365278112269062361892975024117354121390547829732623325954204509519057053443825729859062663786409067209360499 : Int) * 1000000000000000000000 * ((6435 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 2).hi + q11EdgeS003G006082E2AtanSeries.hi) = N3.frac (26927857248688711189044723350650400768785498049629948611090636365278112269062361892975024117354121390547829732623325954204509519057053443825729859062663786409067209360499) (((122737884521484375 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS003G006082E2AtanShifted.lo = N3.frac (134639286243209690370034132836741916999215898161935374082958181258964372853068071044760967109187818885878329902024644107244371089024243013390063762483456014092782713366977) (((613689422607421875 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_34ed42d55a4fd262
  have hBridge21 : q11EdgeS003G006082E2AtanShifted.hi = N3.frac (26927857248688711189044723350650400768785498049629948611090636365278112269062361892975024117354121390547829732623325954204509519057053443825729859062663786409067209360499) (((122737884521484375 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_35a95cf8b61b4106
  have hInt22 : (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt23 : (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt24 : (134639286243209690370034132836741916999215898161935374082958181258964372853068071044760967109187818885878329902024644107244371089024243013390063762483456014092782713366977 : Int) * ((613689422607421875 * 2 ^ 507 : Nat) : Int) = (134639286243209690370034132836741916999215898161935374082958181258964372853068071044760967109187818885878329902024644107244371089024243013390063762483456014092782713366977 : Int) * ((613689422607421875 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 2).lo + q11EdgeS003G006082E2AtanSeries.lo) = q11EdgeS003G006082E2AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((122737884521484375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt27 : (((122737884521484375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt28 : (26927857248688711189044723350650400768785498049629948611090636365278112269062361892975024117354121390547829732623325954204509519057053443825729859062663786409067209360499 : Int) * ((122737884521484375 * 2 ^ 507 : Nat) : Int) = (26927857248688711189044723350650400768785498049629948611090636365278112269062361892975024117354121390547829732623325954204509519057053443825729859062663786409067209360499 : Int) * ((122737884521484375 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 2).hi + q11EdgeS003G006082E2AtanSeries.hi) = q11EdgeS003G006082E2AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS003G006082E2AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_39a769d7994eaa27 : q11EdgeS003G006082E2AtanPositive.lo = N3.frac (53852600963017821072300730848098896304768606351639326493149675878976272336771558491402089260505418758331483974121418376188310010308641643392126488519001057841368476089229) (((122737884521484375 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G006082E2AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_c71c8c034ba8431f : q11EdgeS003G006082E2AtanPositive.hi = N3.frac (269263004815322970937978799079966706609126820847529019049602882621382691894871366079376712877025414131508585497184746078122189681117272526272479269728626294579938259965503) (((613689422607421875 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G006082E2AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G006082E2AtanPositive_exact : atanP q11EdgeS003G006082E2AtanMagnitude = q11EdgeS003G006082E2AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G006082E2AtanMagnitude q11EdgeS003G006082E2AtanReduced q11EdgeS003G006082E2AtanShifted q11EdgeS003G006082E2AtanPositive
    q11EdgeS003G006082E2AtanReduced_exact q11EdgeS003G006082E2AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G006082E2AtanMagnitude = N3.frac (1930154623495619796929) (1114427229050000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1114427229050000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1114427229049999999999 rfl
  have hInt7 : (1 : Int) * 1114427229050000000000 < (1930154623495619796929 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 815727394445619796928 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS003G006082E2AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS003G006082E2AtanShifted.lo = N3.frac (134639286243209690370034132836741916999215898161935374082958181258964372853068071044760967109187818885878329902024644107244371089024243013390063762483456014092782713366977) (((613689422607421875 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_34ed42d55a4fd262
  have hBridge24 : q11EdgeS003G006082E2AtanShifted.hi = N3.frac (26927857248688711189044723350650400768785498049629948611090636365278112269062361892975024117354121390547829732623325954204509519057053443825729859062663786409067209360499) (((122737884521484375 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_35a95cf8b61b4106
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((122737884521484375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt32 : (((122737884521484375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt33 : ((157079632679489661923 : Int) * ((122737884521484375 * 2 ^ 507 : Nat) : Int) - (26927857248688711189044723350650400768785498049629948611090636365278112269062361892975024117354121390547829732623325954204509519057053443825729859062663786409067209360499 : Int) * 100000000000000000000) * (((122737884521484375 * 2 ^ 507 : Nat) : Int) : Int) = (53852600963017821072300730848098896304768606351639326493149675878976272336771558491402089260505418758331483974121418376188310010308641643392126488519001057841368476089229 : Int) * 100000000000000000000 * ((122737884521484375 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G006082E2AtanShifted.hi) = N3.frac (53852600963017821072300730848098896304768606351639326493149675878976272336771558491402089260505418758331483974121418376188310010308641643392126488519001057841368476089229) (((122737884521484375 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt42 : (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt43 : ((314159265358979323847 : Int) * ((613689422607421875 * 2 ^ 507 : Nat) : Int) - (134639286243209690370034132836741916999215898161935374082958181258964372853068071044760967109187818885878329902024644107244371089024243013390063762483456014092782713366977 : Int) * 200000000000000000000) * (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) = (269263004815322970937978799079966706609126820847529019049602882621382691894871366079376712877025414131508585497184746078122189681117272526272479269728626294579938259965503 : Int) * 200000000000000000000 * ((613689422607421875 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G006082E2AtanShifted.lo) = N3.frac (269263004815322970937978799079966706609126820847529019049602882621382691894871366079376712877025414131508585497184746078122189681117272526272479269728626294579938259965503) (((613689422607421875 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS003G006082E2AtanPositive.lo = N3.frac (53852600963017821072300730848098896304768606351639326493149675878976272336771558491402089260505418758331483974121418376188310010308641643392126488519001057841368476089229) (((122737884521484375 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_39a769d7994eaa27
  have hBridge46 : q11EdgeS003G006082E2AtanPositive.hi = N3.frac (269263004815322970937978799079966706609126820847529019049602882621382691894871366079376712877025414131508585497184746078122189681117272526272479269728626294579938259965503) (((613689422607421875 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_c71c8c034ba8431f
  have hInt47 : (((122737884521484375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt48 : (((122737884521484375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt49 : (53852600963017821072300730848098896304768606351639326493149675878976272336771558491402089260505418758331483974121418376188310010308641643392126488519001057841368476089229 : Int) * ((122737884521484375 * 2 ^ 507 : Nat) : Int) = (53852600963017821072300730848098896304768606351639326493149675878976272336771558491402089260505418758331483974121418376188310010308641643392126488519001057841368476089229 : Int) * ((122737884521484375 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G006082E2AtanShifted.hi) = q11EdgeS003G006082E2AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt52 : (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt53 : (269263004815322970937978799079966706609126820847529019049602882621382691894871366079376712877025414131508585497184746078122189681117272526272479269728626294579938259965503 : Int) * ((613689422607421875 * 2 ^ 507 : Nat) : Int) = (269263004815322970937978799079966706609126820847529019049602882621382691894871366079376712877025414131508585497184746078122189681117272526272479269728626294579938259965503 : Int) * ((613689422607421875 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G006082E2AtanShifted.lo) = q11EdgeS003G006082E2AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS003G006082E2AtanValue_exact : atanI q11EdgeS003G006082E2AtanArgument = q11EdgeS003G006082E2AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G006082E2AtanArgument q11EdgeS003G006082E2AtanMagnitude q11EdgeS003G006082E2AtanPositive q11EdgeS003G006082E2AtanValue
    q11EdgeS003G006082E2AtanMagnitude_exact q11EdgeS003G006082E2AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G006082E2AtanArgument = N3.frac (1930154623495619796929) (1114427229050000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1114427229050000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1114427229049999999999 rfl
  have hInt7 : (0 : Int) * 1114427229050000000000 ≤ (1930154623495619796929 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1930154623495619796929 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G006082E2AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G006082E2AtanPositive.lo = N3.frac (53852600963017821072300730848098896304768606351639326493149675878976272336771558491402089260505418758331483974121418376188310010308641643392126488519001057841368476089229) (((122737884521484375 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_39a769d7994eaa27
  have hBridge10 : q11EdgeS003G006082E2AtanPositive.hi = N3.frac (269263004815322970937978799079966706609126820847529019049602882621382691894871366079376712877025414131508585497184746078122189681117272526272479269728626294579938259965503) (((613689422607421875 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_c71c8c034ba8431f
  have hInt11 : 0 < ((122737884521484375 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 122737884521484375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt12 : (1151383694706 : Int) * ((122737884521484375 * 2 ^ 507 : Nat) : Int) ≤ (53852600963017821072300730848098896304768606351639326493149675878976272336771558491402089260505418758331483974121418376188310010308641643392126488519001057841368476089229 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 48199177304232080598725690065923071571201597028440063228854788589279502573594661129760004186680138132514263015507386320785171281839993130415011006587381936280712410824704 rfl
  have hInt13 : (53852600963017821072300730848098896304768606351639326493149675878976272336771558491402089260505418758331483974121418376188310010308641643392126488519001057841368476089229 : Int) * 1099511627776 < ((1151383694706 : Int)+1) * ((122737884521484375 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 3227259614253449024162190058797632883178509334565605521938619500805021303026629789853870432746603203584261917014217822145280490310330366406690836766218063719287589175295 rfl
  have hBridge14 : (rdn q11EdgeS003G006082E2AtanPositive.lo) = N3.frac (1151383694706) 1099511627776 := root129_rdn_cert (1151383694706 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((613689422607421875 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 613689422607421875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt16 : ((1151383694708 : Int)-1) * ((613689422607421875 * 2 ^ 507 : Nat) : Int) < (269263004815322970937978799079966706609126820847529019049602882621382691894871366079376712877025414131508585497184746078122189681117272526272479269728626294579938259965503 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 241001622599691869732661469967051200101028503255940735308628504236794789843617333249318415283911623631454224824652459915106715832022207470435061691007202368251257136611327 rfl
  have hInt17 : (269263004815322970937978799079966706609126820847529019049602882621382691894871366079376712877025414131508585497184746078122189681117272526272479269728626294579938259965503 : Int) * 1099511627776 ≤ (1151383694708 : Int) * ((613689422607421875 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 16130561992735778381777930656552322170872028559087608445338536213627829539489121348750957813222083049038399837955560799545543028729410013673447525760797631748742863388672 rfl
  have hBridge18 : (rup q11EdgeS003G006082E2AtanPositive.hi) = N3.frac (1151383694708) 1099511627776 := root129_rup_cert (1151383694708 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G006082E2AtanValue.lo = N3.frac (575691847353) (549755813888) := rfl
  have hBridge20 : q11EdgeS003G006082E2AtanValue.hi = N3.frac (287845923677) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1151383694706 : Int) * 549755813888 = (575691847353 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G006082E2AtanPositive.lo) = q11EdgeS003G006082E2AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1151383694708 : Int) * 274877906944 = (287845923677 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G006082E2AtanPositive.hi) = q11EdgeS003G006082E2AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G006082E2 : EV := ⟨⟨((-31870979685 : Rat) / 68719476736), ((-127483918739 : Rat) / 274877906944)⟩, ⟨((-898755788273 : Rat) / 1099511627776), ((-224688947067 : Rat) / 274877906944)⟩, ⟨((575691847353 : Rat) / 549755813888), ((287845923677 : Rat) / 274877906944)⟩⟩
theorem q11EdgeS003G006082E2AtU_exact : edge q11EdgeS003G006082E2U q11EdgeS003G006082Y = q11EdgeS003G006082E2 := by
  refine q11Edge082_exact q11EdgeS003G006082E2U q11EdgeS003G006082Y q11EdgeS003G006082E2LogArgument q11EdgeS003G006082E2AtanArgument q11EdgeS003G006082E2LogValue q11EdgeS003G006082E2AtanValue q11EdgeS003G006082E2
    q11EdgeS003G006082E2LogArgument_exact q11EdgeS003G006082E2AtanArgument_exact q11EdgeS003G006082E2LogValue_exact q11EdgeS003G006082E2AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G006082E2U = N3.frac (1930154623495619796929) (5047365536463761605000) := rfl
  have hBridge5 : q11EdgeS003G006082Y = N3.frac (222885445810000000) (1009473107292752321) := rfl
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
  have hInt17 : 0 < (5047365536463761605000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5047365536463761604999 rfl
  have hInt18 : (0 : Int) * 5047365536463761605000 ≤ (1930154623495619796929 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1930154623495619796929 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G006082E2U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1009473107292752321 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1009473107292752320 rfl
  have hInt22 : (0 : Int) * 1009473107292752321 ≤ (222885445810000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 222885445810000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G006082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G006082E2LogValue.lo = N3.frac (-898755788273) (549755813888) := rfl
  have hBridge25 : q11EdgeS003G006082E2LogValue.hi = N3.frac (-224688947067) (137438953472) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (-898755788273 : Int) * (1099511627776 : Int) = (-898755788273 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G006082E2LogValue.lo) = N3.frac (-898755788273) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (-224688947067 : Int) * (274877906944 : Int) = (-224688947067 : Int) * 2 * 137438953472 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G006082E2LogValue.hi) = N3.frac (-224688947067) (274877906944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G006082E2AtanValue.lo = N3.frac (575691847353) (549755813888) := rfl
  have hBridge37 : q11EdgeS003G006082E2AtanValue.hi = N3.frac (287845923677) (274877906944) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((-898755788273 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-1998267416049 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G006082E2LogValue.lo) - (1 : Rat)) = N3.frac (-1998267416049) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5047365536463761605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5549637096977754005149560340480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (1930154623495619796929 : Int) * (-1998267416049 : Int) * (5549637096977754005149560340480000 : Int) = (-3856965092067622635479042935513521 : Int) * 5047365536463761605000 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS003G006082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G006082E2LogValue.lo) - (1 : Rat))) = N3.frac (-3856965092067622635479042935513521) (5549637096977754005149560340480000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1009473107292752321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (4335653982013870316523094016 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (222885445810000000 : Int) * (575691847353 : Int) * (4335653982013870316523094016 : Int) = (1002447922237936511257265625 : Int) * 1009473107292752321 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS003G006082Y * q11EdgeS003G006082E2AtanValue.lo) = N3.frac (1002447922237936511257265625) (4335653982013870316523094016) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (5549637096977754005149560340480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (4335653982013870316523094016 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (5549637096977754005149560340480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-3856965092067622635479042935513521 : Int) * 4335653982013870316523094016 + (1002447922237936511257265625 : Int) * 5549637096977754005149560340480000) * (5549637096977754005149560340480000 : Int) = (-2573831751603063901069742935513521 : Int) * 5549637096977754005149560340480000 * 4335653982013870316523094016 := rfl
  have hBridge57 : ((q11EdgeS003G006082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G006082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS003G006082Y * q11EdgeS003G006082E2AtanValue.lo)) = N3.frac (-2573831751603063901069742935513521) (5549637096977754005149560340480000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((-224688947067 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-499566854011 : Int) * 274877906944 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G006082E2LogValue.hi) - (1 : Rat)) = N3.frac (-499566854011) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5047365536463761605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (1387409274244438501287390085120000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (1930154623495619796929 : Int) * (-499566854011 : Int) * (1387409274244438501287390085120000 : Int) = (-964241273014492965590391209132219 : Int) * 5047365536463761605000 * 274877906944 := rfl
  have hBridge67 : (q11EdgeS003G006082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G006082E2LogValue.hi) - (1 : Rat))) = N3.frac (-964241273014492965590391209132219) (1387409274244438501287390085120000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1009473107292752321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (2167826991006935158261547008 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (222885445810000000 : Int) * (287845923677 : Int) * (2167826991006935158261547008 : Int) = (501223961119838901901328125 : Int) * 1009473107292752321 * 274877906944 := rfl
  have hBridge72 : (q11EdgeS003G006082Y * q11EdgeS003G006082E2AtanValue.hi) = N3.frac (501223961119838901901328125) (2167826991006935158261547008) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (1387409274244438501287390085120000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (2167826991006935158261547008 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1387409274244438501287390085120000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-964241273014492965590391209132219 : Int) * 2167826991006935158261547008 + (501223961119838901901328125 : Int) * 1387409274244438501287390085120000) * (1387409274244438501287390085120000 : Int) = (-643457937897796068373541209132219 : Int) * 1387409274244438501287390085120000 * 2167826991006935158261547008 := rfl
  have hBridge77 : ((q11EdgeS003G006082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G006082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS003G006082Y * q11EdgeS003G006082E2AtanValue.hi)) = N3.frac (-643457937897796068373541209132219) (1387409274244438501287390085120000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (5549637096977754005149560340480000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-509935674960 : Int) * 5549637096977754005149560340480000 ≤ (-2573831751603063901069742935513521 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3767877426646685241568137213640704 rfl
  have hInt80 : (-2573831751603063901069742935513521 : Int) * 1099511627776 < ((-509935674960 : Int)+1) * 5549637096977754005149560340480000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1781759670331068763581423126839295 rfl
  have hBridge81 : (rdn ((q11EdgeS003G006082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G006082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS003G006082Y * q11EdgeS003G006082E2AtanValue.lo))) = N3.frac (-509935674960) 1099511627776 := root129_rdn_cert (-509935674960 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (1387409274244438501287390085120000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-509935674956 : Int)-1) * 1387409274244438501287390085120000 < (-643457937897796068373541209132219 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 45188697177488826235533242925055 rfl
  have hInt84 : (-643457937897796068373541209132219 : Int) * 1099511627776 ≤ (-509935674956 : Int) * 1387409274244438501287390085120000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1342220577066949675051856842194944 rfl
  have hBridge85 : (rup ((q11EdgeS003G006082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G006082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS003G006082Y * q11EdgeS003G006082E2AtanValue.hi))) = N3.frac (-509935674956) 1099511627776 := root129_rup_cert (-509935674956 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G006082E2.g.lo = N3.frac (-31870979685) (68719476736) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-509935674960 : Int) * 68719476736 = (-31870979685 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G006082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G006082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS003G006082Y * q11EdgeS003G006082E2AtanValue.lo))) = q11EdgeS003G006082E2.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G006082E2.g.hi = N3.frac (-127483918739) (274877906944) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-509935674956 : Int) * 274877906944 = (-127483918739 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G006082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G006082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS003G006082Y * q11EdgeS003G006082E2AtanValue.hi))) = q11EdgeS003G006082E2.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G006082E2.l.lo = N3.frac (-898755788273) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (-898755788273 : Int) * 1099511627776 = (-898755788273 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G006082E2LogValue.lo) = q11EdgeS003G006082E2.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G006082E2.l.hi = N3.frac (-224688947067) (274877906944) := rfl
  have hInt102 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (-224688947067 : Int) * 274877906944 = (-224688947067 : Int) * 274877906944 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G006082E2LogValue.hi) = q11EdgeS003G006082E2.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G006082E2.a.lo = N3.frac (575691847353) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (575691847353 : Int) * 549755813888 = (575691847353 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS003G006082E2AtanValue.lo = q11EdgeS003G006082E2.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G006082E2.a.hi = N3.frac (287845923677) (274877906944) := rfl
  have hInt112 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (287845923677 : Int) * 274877906944 = (287845923677 : Int) * 274877906944 := rfl
  have hBridge115 : q11EdgeS003G006082E2AtanValue.hi = q11EdgeS003G006082E2.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G006082E2_exact : edge (q11EdgeS003G006082X - 2) q11EdgeS003G006082Y = q11EdgeS003G006082E2 := by
  rw [q11EdgeS003G006082E2U_exact]
  exact q11EdgeS003G006082E2AtU_exact

end Li2Lean.P0.Q11Data
end
