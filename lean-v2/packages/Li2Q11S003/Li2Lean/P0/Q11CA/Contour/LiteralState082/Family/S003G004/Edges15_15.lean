/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S003G004.Coordinates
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
def q11EdgeS003G004082E2U : Rat := ((483342269592151318441 : Rat) / 1261467645059924045000)
def q11EdgeS003G004082E2LogArgument : Rat := ((308791596397926490524497149189414586670481 : Rat) / 1591300619533030512853638941169162025000000)
def q11EdgeS003G004082E2AtanArgument : Rat := ((483342269592151318441 : Rat) / 274174847175000000000)
theorem q11EdgeS003G004082E2U_exact : q11EdgeS003G004082X - 2 = q11EdgeS003G004082E2U := by
  have hBridge1 : q11EdgeS003G004082X = N3.frac (3006277559711999408441) (1261467645059924045000) := rfl
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt3 : (1261467645059924045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1261467645059924045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((3006277559711999408441 : Int) * 1 - (2 : Int) * 1261467645059924045000) * (1261467645059924045000 : Int) = (483342269592151318441 : Int) * 1261467645059924045000 * 1 := rfl
  have hBridge7 : (q11EdgeS003G004082X - (2 : Rat)) = N3.frac (483342269592151318441) (1261467645059924045000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS003G004082E2U = N3.frac (483342269592151318441) (1261467645059924045000) := rfl
  have hInt9 : (1261467645059924045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1261467645059924045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (483342269592151318441 : Int) * 1261467645059924045000 = (483342269592151318441 : Int) * 1261467645059924045000 := rfl
  have hBridge12 : (q11EdgeS003G004082X - (2 : Rat)) = q11EdgeS003G004082E2U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS003G004082E2LogArgument_exact : q11EdgeS003G004082E2U ^ 2 + q11EdgeS003G004082Y ^ 2 = q11EdgeS003G004082E2LogArgument := by
  have hBridge1 : q11EdgeS003G004082E2U = N3.frac (483342269592151318441) (1261467645059924045000) := rfl
  have hInt2 : (1261467645059924045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1261467645059924045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1591300619533030512853638941169162025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (483342269592151318441 : Int) * (483342269592151318441 : Int) * (1591300619533030512853638941169162025000000 : Int) = (233619749574491885043872149189414586670481 : Int) * 1261467645059924045000 * 1261467645059924045000 := rfl
  have hBridge6 : (q11EdgeS003G004082E2U * q11EdgeS003G004082E2U) = N3.frac (233619749574491885043872149189414586670481) (1591300619533030512853638941169162025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G004082E2U ^ 2) = (q11EdgeS003G004082E2U * q11EdgeS003G004082E2U) := pow_two q11EdgeS003G004082E2U
  have hBridge8 : (q11EdgeS003G004082E2U ^ 2) = N3.frac (233619749574491885043872149189414586670481) (1591300619533030512853638941169162025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G004082Y = N3.frac (54834969435000000) (252293529011984809) := rfl
  have hInt10 : (252293529011984809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (252293529011984809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (63652024781321220514145557646766481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (54834969435000000 : Int) * (54834969435000000 : Int) * (63652024781321220514145557646766481 : Int) = (3006873872937384219225000000000000 : Int) * 252293529011984809 * 252293529011984809 := rfl
  have hBridge14 : (q11EdgeS003G004082Y * q11EdgeS003G004082Y) = N3.frac (3006873872937384219225000000000000) (63652024781321220514145557646766481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS003G004082Y ^ 2) = (q11EdgeS003G004082Y * q11EdgeS003G004082Y) := pow_two q11EdgeS003G004082Y
  have hBridge16 : (q11EdgeS003G004082Y ^ 2) = N3.frac (3006873872937384219225000000000000) (63652024781321220514145557646766481) := hBridge15.trans hBridge14
  have hInt17 : (1591300619533030512853638941169162025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (63652024781321220514145557646766481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1591300619533030512853638941169162025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((233619749574491885043872149189414586670481 : Int) * 63652024781321220514145557646766481 + (3006873872937384219225000000000000 : Int) * 1591300619533030512853638941169162025000000) * (1591300619533030512853638941169162025000000 : Int) = (308791596397926490524497149189414586670481 : Int) * 1591300619533030512853638941169162025000000 * 63652024781321220514145557646766481 := rfl
  have hBridge21 : ((q11EdgeS003G004082E2U ^ 2) + (q11EdgeS003G004082Y ^ 2)) = N3.frac (308791596397926490524497149189414586670481) (1591300619533030512853638941169162025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G004082E2LogArgument = N3.frac (308791596397926490524497149189414586670481) (1591300619533030512853638941169162025000000) := rfl
  have hInt23 : (1591300619533030512853638941169162025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1591300619533030512853638941169162025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (308791596397926490524497149189414586670481 : Int) * 1591300619533030512853638941169162025000000 = (308791596397926490524497149189414586670481 : Int) * 1591300619533030512853638941169162025000000 := rfl
  have hBridge26 : ((q11EdgeS003G004082E2U ^ 2) + (q11EdgeS003G004082Y ^ 2)) = q11EdgeS003G004082E2LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G004082E2AtanArgument_exact : q11EdgeS003G004082E2U / q11EdgeS003G004082Y = q11EdgeS003G004082E2AtanArgument := by
  have hBridge1 : q11EdgeS003G004082E2U = N3.frac (483342269592151318441) (1261467645059924045000) := rfl
  have hBridge2 : q11EdgeS003G004082Y = N3.frac (54834969435000000) (252293529011984809) := rfl
  have hInt3 : (1261467645059924045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (252293529011984809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274174847175000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (54834969435000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (483342269592151318441 : Int) * 252293529011984809 * (274174847175000000000 : Int) = (483342269592151318441 : Int) * 1261467645059924045000 * (54834969435000000 : Int) := rfl
  have hBridge8 : (q11EdgeS003G004082E2U / q11EdgeS003G004082Y) = N3.frac (483342269592151318441) (274174847175000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G004082E2AtanArgument = N3.frac (483342269592151318441) (274174847175000000000) := rfl
  have hInt10 : (274174847175000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (274174847175000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (483342269592151318441 : Int) * 274174847175000000000 = (483342269592151318441 : Int) * 274174847175000000000 := rfl
  have hBridge13 : (q11EdgeS003G004082E2U / q11EdgeS003G004082Y) = q11EdgeS003G004082E2AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G004082E2LogK : Int := -2
def q11EdgeS003G004082E2LogDown : Rat := ((426720063615 : Rat) / 549755813888)
def q11EdgeS003G004082E2LogUp : Rat := ((853440127231 : Rat) / 1099511627776)
def q11EdgeS003G004082E2LogY : Rat := ((-123035750273 : Rat) / 976475877503)
theorem q11EdgeS003G004082E2LogK_exact : logRed q11EdgeS003G004082E2LogArgument = q11EdgeS003G004082E2LogK := by
  have hBridge1 : q11EdgeS003G004082E2LogArgument = N3.frac (308791596397926490524497149189414586670481) (1591300619533030512853638941169162025000000) := rfl
  have hInt2 : (1591300619533030512853638941169162025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-364040361627246173451588427292897706472079 : Int) * 308791596397926490524497149189414586670481 + (70641966100122206436011065943553781363416 : Int) * 1591300619533030512853638941169162025000000 = 1 := rfl
  have hBridge4 : q11EdgeS003G004082E2LogArgument.num = (308791596397926490524497149189414586670481 : Int) ∧ q11EdgeS003G004082E2LogArgument.den = (1591300619533030512853638941169162025000000 : Nat) := N3.canonical hInt2 (-364040361627246173451588427292897706472079) (70641966100122206436011065943553781363416) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 137 ≤ 308791596397926490524497149189414586670481 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (308791596397926490524497149189414586670481 : Nat) < 2 ^ (137 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 308791596397926490524497149189414586670481 = 137 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 140 ≤ 1591300619533030512853638941169162025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (1591300619533030512853638941169162025000000 : Nat) < 2 ^ (140 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 1591300619533030512853638941169162025000000 = 140 := N3.log2 hInt8 hInt9
  have hInt11 : (-3 : Int) < 0 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt12 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge13 : ((2 : Rat) ^ 3) = 8 := by exact_mod_cast hInt12
  have hBridge14 : ((1 : Rat) / 8) = N3.frac (1) (8) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge15 : pow2z (-3 : Int) = ((1 : Rat) / 8) := by rw [root129_pow2z_neg _ hInt11]; change 1 / (2 : Rat) ^ 3 = ((1 : Rat) / 8); rw [hBridge13]
  have hBridge16 : pow2z (-3 : Int) = ((1 : Rat) / 8) := hBridge15
  have hBridge17 : pow2z (-3 : Int) = N3.frac (1) (8) := hBridge16.trans hBridge14
  have hInt18 : (1591300619533030512853638941169162025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (198912577441628814106704867646145253125000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (308791596397926490524497149189414586670481 : Int) * 8 * (198912577441628814106704867646145253125000 : Int) = (308791596397926490524497149189414586670481 : Int) * 1591300619533030512853638941169162025000000 * (1 : Int) := rfl
  have hBridge23 : (q11EdgeS003G004082E2LogArgument / pow2z (-3 : Int)) = N3.frac (308791596397926490524497149189414586670481) (198912577441628814106704867646145253125000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge17).trans (N3.div hInt18 hInt21 hInt19 hInt20 hInt22)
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
  have hInt41 : 0 < (198912577441628814106704867646145253125000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 198912577441628814106704867646145253124999 rfl
  have hInt42 : (4 : Int) * 198912577441628814106704867646145253125000 < (308791596397926490524497149189414586670481 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 130724479427264215146671976983662747511442 rfl
  have hBridge43 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS003G004082E2LogArgument / pow2z (-3 : Int)) := by simpa only [hBridge31, hBridge23] using N3.lt hInt40 hInt41 hInt42
  have hInt44 : (137 : Int) - 140 = -3 := rfl
  have he : (Nat.log2 q11EdgeS003G004082E2LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G004082E2LogArgument.den : Int) = -3 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 308791596397926490524497149189414586670481 : Int) - (Nat.log2 1591300619533030512853638941169162025000000 : Int)) = -3
    rw [hBridge7, hBridge10]
    exact hInt44
  exact root129_logRed_upper q11EdgeS003G004082E2LogArgument (-3) he hBridge43
theorem q11EdgeS003G004082E2LogDown_exact : rdn (q11EdgeS003G004082E2LogArgument / pow2z q11EdgeS003G004082E2LogK) = q11EdgeS003G004082E2LogDown := by
  have hInt1 : (-2 : Int) < 0 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1 rfl
  have hInt2 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge3 : ((2 : Rat) ^ 2) = 4 := by exact_mod_cast hInt2
  have hBridge4 : ((1 : Rat) / 4) = N3.frac (1) (4) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : pow2z (-2 : Int) = ((1 : Rat) / 4) := by rw [root129_pow2z_neg _ hInt1]; change 1 / (2 : Rat) ^ 2 = ((1 : Rat) / 4); rw [hBridge3]
  have hBridge6 : pow2z (-2 : Int) = ((1 : Rat) / 4) := hBridge5
  have hBridge7 : pow2z (-2 : Int) = N3.frac (1) (4) := hBridge6.trans hBridge4
  have hBridge8 : pow2z q11EdgeS003G004082E2LogK = pow2z (-2 : Int) := by simp only [q11EdgeS003G004082E2LogK]
  have hBridge9 : pow2z q11EdgeS003G004082E2LogK = N3.frac (1) (4) := hBridge8.trans hBridge7
  have hBridge10 : q11EdgeS003G004082E2LogArgument = N3.frac (308791596397926490524497149189414586670481) (1591300619533030512853638941169162025000000) := rfl
  have hInt11 : (1591300619533030512853638941169162025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (397825154883257628213409735292290506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (308791596397926490524497149189414586670481 : Int) * 4 * (397825154883257628213409735292290506250000 : Int) = (308791596397926490524497149189414586670481 : Int) * 1591300619533030512853638941169162025000000 * (1 : Int) := rfl
  have hBridge16 : (q11EdgeS003G004082E2LogArgument / pow2z q11EdgeS003G004082E2LogK) = N3.frac (308791596397926490524497149189414586670481) (397825154883257628213409735292290506250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge9).trans (N3.div hInt11 hInt14 hInt12 hInt13 hInt15)
  have hInt17 : 0 < (397825154883257628213409735292290506250000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt18 : (853440127230 : Int) * 397825154883257628213409735292290506250000 ≤ (308791596397926490524497149189414586670481 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 171927808460458429151720246457686251380256 rfl
  have hInt19 : (308791596397926490524497149189414586670481 : Int) * 1099511627776 < ((853440127230 : Int)+1) * 397825154883257628213409735292290506250000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 225897346422799199061689488834604254869743 rfl
  have hBridge20 : (rdn (q11EdgeS003G004082E2LogArgument / pow2z q11EdgeS003G004082E2LogK)) = N3.frac (853440127230) 1099511627776 := root129_rdn_cert (853440127230 : Int) hInt17 hBridge16 hInt18 hInt19
  have hBridge21 : q11EdgeS003G004082E2LogDown = N3.frac (426720063615) (549755813888) := rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (853440127230 : Int) * 549755813888 = (426720063615 : Int) * 1099511627776 := rfl
  have hBridge25 : (rdn (q11EdgeS003G004082E2LogArgument / pow2z q11EdgeS003G004082E2LogK)) = q11EdgeS003G004082E2LogDown := by simpa only [hBridge20, hBridge21] using N3.eq hInt22 hInt23 hInt24
  exact hBridge25
theorem q11EdgeS003G004082E2LogUp_exact : rup (q11EdgeS003G004082E2LogArgument / pow2z q11EdgeS003G004082E2LogK) = q11EdgeS003G004082E2LogUp := by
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
  have hBridge15 : pow2z q11EdgeS003G004082E2LogK = pow2z (-2 : Int) := by simp only [q11EdgeS003G004082E2LogK]
  have hBridge16 : pow2z q11EdgeS003G004082E2LogK = N3.frac (1) (4) := hBridge15.trans hBridge14
  have hBridge17 : q11EdgeS003G004082E2LogArgument = N3.frac (308791596397926490524497149189414586670481) (1591300619533030512853638941169162025000000) := rfl
  have hInt18 : (1591300619533030512853638941169162025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (397825154883257628213409735292290506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (308791596397926490524497149189414586670481 : Int) * 4 * (397825154883257628213409735292290506250000 : Int) = (308791596397926490524497149189414586670481 : Int) * 1591300619533030512853638941169162025000000 * (1 : Int) := rfl
  have hBridge23 : (q11EdgeS003G004082E2LogArgument / pow2z q11EdgeS003G004082E2LogK) = N3.frac (308791596397926490524497149189414586670481) (397825154883257628213409735292290506250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge17 hBridge16).trans (N3.div hInt18 hInt21 hInt19 hInt20 hInt22)
  have hInt24 : 0 < (397825154883257628213409735292290506250000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt25 : ((853440127231 : Int)-1) * 397825154883257628213409735292290506250000 < (308791596397926490524497149189414586670481 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 171927808460458429151720246457686251380255 rfl
  have hInt26 : (308791596397926490524497149189414586670481 : Int) * 1099511627776 ≤ (853440127231 : Int) * 397825154883257628213409735292290506250000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 225897346422799199061689488834604254869744 rfl
  have hBridge27 : (rup (q11EdgeS003G004082E2LogArgument / pow2z q11EdgeS003G004082E2LogK)) = N3.frac (853440127231) 1099511627776 := root129_rup_cert (853440127231 : Int) hInt24 hBridge23 hInt25 hInt26
  have hBridge28 : q11EdgeS003G004082E2LogUp = N3.frac (853440127231) (1099511627776) := rfl
  have hInt29 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (853440127231 : Int) * 1099511627776 = (853440127231 : Int) * 1099511627776 := rfl
  have hBridge32 : (rup (q11EdgeS003G004082E2LogArgument / pow2z q11EdgeS003G004082E2LogK)) = q11EdgeS003G004082E2LogUp := by simpa only [hBridge27, hBridge28] using N3.eq hInt29 hInt30 hInt31
  exact hBridge32
theorem q11EdgeS003G004082E2LogY_exact : logCoordinate q11EdgeS003G004082E2LogDown = q11EdgeS003G004082E2LogY := by
  have hBridge1 : q11EdgeS003G004082E2LogDown = N3.frac (426720063615) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((426720063615 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-123035750273 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS003G004082E2LogDown - (1 : Rat)) = N3.frac (-123035750273) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((426720063615 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (976475877503 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS003G004082E2LogDown + (1 : Rat)) = N3.frac (976475877503) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (976475877503 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (976475877503 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-123035750273 : Int) * 549755813888 * (976475877503 : Int) = (-123035750273 : Int) * 549755813888 * (976475877503 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G004082E2LogDown - (1 : Rat)) / (q11EdgeS003G004082E2LogDown + (1 : Rat))) = N3.frac (-123035750273) (976475877503) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G004082E2LogDown = ((q11EdgeS003G004082E2LogDown - (1 : Rat)) / (q11EdgeS003G004082E2LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G004082E2LogDown = N3.frac (-123035750273) (976475877503) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G004082E2LogY = N3.frac (-123035750273) (976475877503) := rfl
  have hInt23 : (976475877503 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (976475877503 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-123035750273 : Int) * 976475877503 = (-123035750273 : Int) * 976475877503 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G004082E2LogDown = q11EdgeS003G004082E2LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G004082E2LogH0 : Rat := ((392224425300510373467018344953673910967881435287599102813952726107302064635830193972823734380879912317136047713933237003316 : Rat) / 390139919481905527231182909576657663841484612283496988467136262328195894607152402754517430791505734269117812179288568854255)
def q11EdgeS003G004082E2LogH1 : Rat := ((137702069701270637241440066239371058148313638170669858760001763368983384642196440500959421336752709 : Rat) / 409163939850186897634760424818580820883115374281857421437214214670287591550352949181364566234547695)
def q11EdgeS003G004082E2LogH2 : Rat := ((86808526462030792717851711651839175747248596832132109988587170869732459936 : Rat) / 429115610358585677346924843202224137342552351471083882379099511539457135855)
def q11EdgeS003G004082E2LogH3 : Rat := ((13019126435418419035071893384091405360649401629657 : Rat) / 90008033025023386371203593272199174253808494738019)
def q11EdgeS003G004082E2LogH4 : Rat := ((10624796695404952652835860 : Rat) / 94397008795180132289985891)
def q11EdgeS003G004082E2LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G004082E2LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G004082E2LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G004082E2LogP1 : Rat := ((15137795845240019574529 : Rat) / 953505139345253861515009)
def q11EdgeS003G004082E2LogP2 : Rat := ((229152863052165998661105137460167082185571841 : Rat) / 909172050757811983547511043153527012664732270081)
def q11EdgeS003G004082E2LogP3 : Rat := ((3468869258235933645474236000283189948468648296390232973699383237889 : Rat) / 866900222946637732013989582226715428974853235295118954301211134423145729)
def q11EdgeS003G004082E2LogP4 : Rat := ((52511034645004744891614109402322093676493774268804731607043842262477263183112832172129281 : Rat) / 826593817879165449767192777411274385622455301579509942297402453879368871818894846831039527746561)
def q11EdgeS003G004082E2LogP5 : Rat := ((794901322078407553419132658077918227766526837703528696305964327891468415459586086472188052920392097917602683649 : Rat) / 788161453498799044911480625407389219881787095522216138317446994602415948701317985362661476346476230846702650867249634049)
def q11EdgeS003G004082E2LogP6 : Rat := ((12033053930734316503482560869905236294333964361828041526312354444602987802478417721986150674026454394681548504152718341434101565176321 : Rat) / 751515996544930204969131147548643676199897519588716049605540746021918498630327400576728101973609464921901315523119099364573297937745679970941441)
theorem q11EdgeS003G004082E2LogH6_exact : hsum (q11EdgeS003G004082E2LogY ^ 2) 6 0 = q11EdgeS003G004082E2LogH6 := by
  have hBridge1 : q11EdgeS003G004082E2LogY = N3.frac (-123035750273) (976475877503) := rfl
  have hInt2 : (976475877503 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (976475877503 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (953505139345253861515009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-123035750273 : Int) * (-123035750273 : Int) * (953505139345253861515009 : Int) = (15137795845240019574529 : Int) * 976475877503 * 976475877503 := rfl
  have hBridge6 : (q11EdgeS003G004082E2LogY * q11EdgeS003G004082E2LogY) = N3.frac (15137795845240019574529) (953505139345253861515009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G004082E2LogY ^ 2) = (q11EdgeS003G004082E2LogY * q11EdgeS003G004082E2LogY) := pow_two q11EdgeS003G004082E2LogY
  have hBridge8 : (q11EdgeS003G004082E2LogY ^ 2) = N3.frac (15137795845240019574529) (953505139345253861515009) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G004082E2LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G004082E2LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G004082E2LogH5_exact : hsum (q11EdgeS003G004082E2LogY ^ 2) 5 1 = q11EdgeS003G004082E2LogH5 := by
  have hBridge1 : q11EdgeS003G004082E2LogY = N3.frac (-123035750273) (976475877503) := rfl
  have hInt2 : (976475877503 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (976475877503 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (953505139345253861515009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-123035750273 : Int) * (-123035750273 : Int) * (953505139345253861515009 : Int) = (15137795845240019574529 : Int) * 976475877503 * 976475877503 := rfl
  have hBridge6 : (q11EdgeS003G004082E2LogY * q11EdgeS003G004082E2LogY) = N3.frac (15137795845240019574529) (953505139345253861515009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G004082E2LogY ^ 2) = (q11EdgeS003G004082E2LogY * q11EdgeS003G004082E2LogY) := pow_two q11EdgeS003G004082E2LogY
  have hBridge8 : (q11EdgeS003G004082E2LogY ^ 2) = N3.frac (15137795845240019574529) (953505139345253861515009) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G004082E2LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G004082E2LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (953505139345253861515009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (15137795845240019574529 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 953505139345253861515009 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G004082E2LogY ^ 2) * q11EdgeS003G004082E2LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G004082E2LogY ^ 2) * q11EdgeS003G004082E2LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G004082E2LogY ^ 2) * q11EdgeS003G004082E2LogH6)) = q11EdgeS003G004082E2LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G004082E2LogY ^ 2) 5 0 q11EdgeS003G004082E2LogH6 q11EdgeS003G004082E2LogH5 q11EdgeS003G004082E2LogH6_exact hBridge32
theorem q11EdgeS003G004082E2LogH4_exact : hsum (q11EdgeS003G004082E2LogY ^ 2) 4 2 = q11EdgeS003G004082E2LogH4 := by
  have hBridge1 : q11EdgeS003G004082E2LogY = N3.frac (-123035750273) (976475877503) := rfl
  have hInt2 : (976475877503 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (976475877503 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (953505139345253861515009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-123035750273 : Int) * (-123035750273 : Int) * (953505139345253861515009 : Int) = (15137795845240019574529 : Int) * 976475877503 * 976475877503 := rfl
  have hBridge6 : (q11EdgeS003G004082E2LogY * q11EdgeS003G004082E2LogY) = N3.frac (15137795845240019574529) (953505139345253861515009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G004082E2LogY ^ 2) = (q11EdgeS003G004082E2LogY * q11EdgeS003G004082E2LogY) := pow_two q11EdgeS003G004082E2LogY
  have hBridge8 : (q11EdgeS003G004082E2LogY ^ 2) = N3.frac (15137795845240019574529) (953505139345253861515009) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G004082E2LogH4 = N3.frac (10624796695404952652835860) (94397008795180132289985891) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G004082E2LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (953505139345253861515009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (10488556532797792476665099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (15137795845240019574529 : Int) * (1 : Int) * (10488556532797792476665099 : Int) = (15137795845240019574529 : Int) * 953505139345253861515009 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G004082E2LogY ^ 2) * q11EdgeS003G004082E2LogH5) = N3.frac (15137795845240019574529) (10488556532797792476665099) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (10488556532797792476665099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (94397008795180132289985891 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 10488556532797792476665099 + (15137795845240019574529 : Int) * 9) * (94397008795180132289985891 : Int) = (10624796695404952652835860 : Int) * 9 * 10488556532797792476665099 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G004082E2LogY ^ 2) * q11EdgeS003G004082E2LogH5)) = N3.frac (10624796695404952652835860) (94397008795180132289985891) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (94397008795180132289985891 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (94397008795180132289985891 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (10624796695404952652835860 : Int) * 94397008795180132289985891 = (10624796695404952652835860 : Int) * 94397008795180132289985891 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G004082E2LogY ^ 2) * q11EdgeS003G004082E2LogH5)) = q11EdgeS003G004082E2LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G004082E2LogY ^ 2) 4 1 q11EdgeS003G004082E2LogH5 q11EdgeS003G004082E2LogH4 q11EdgeS003G004082E2LogH5_exact hBridge32
theorem q11EdgeS003G004082E2LogH3_exact : hsum (q11EdgeS003G004082E2LogY ^ 2) 3 3 = q11EdgeS003G004082E2LogH3 := by
  have hBridge1 : q11EdgeS003G004082E2LogY = N3.frac (-123035750273) (976475877503) := rfl
  have hInt2 : (976475877503 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (976475877503 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (953505139345253861515009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-123035750273 : Int) * (-123035750273 : Int) * (953505139345253861515009 : Int) = (15137795845240019574529 : Int) * 976475877503 * 976475877503 := rfl
  have hBridge6 : (q11EdgeS003G004082E2LogY * q11EdgeS003G004082E2LogY) = N3.frac (15137795845240019574529) (953505139345253861515009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G004082E2LogY ^ 2) = (q11EdgeS003G004082E2LogY * q11EdgeS003G004082E2LogY) := pow_two q11EdgeS003G004082E2LogY
  have hBridge8 : (q11EdgeS003G004082E2LogY ^ 2) = N3.frac (15137795845240019574529) (953505139345253861515009) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G004082E2LogH3 = N3.frac (13019126435418419035071893384091405360649401629657) (90008033025023386371203593272199174253808494738019) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G004082E2LogH4 = N3.frac (10624796695404952652835860) (94397008795180132289985891) := rfl
  have hInt19 : (953505139345253861515009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (94397008795180132289985891 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (90008033025023386371203593272199174253808494738019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (15137795845240019574529 : Int) * (10624796695404952652835860 : Int) * (90008033025023386371203593272199174253808494738019 : Int) = (160836003272220982042808630920094752962473809940 : Int) * 953505139345253861515009 * 94397008795180132289985891 := rfl
  have hBridge23 : ((q11EdgeS003G004082E2LogY ^ 2) * q11EdgeS003G004082E2LogH4) = N3.frac (160836003272220982042808630920094752962473809940) (90008033025023386371203593272199174253808494738019) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (90008033025023386371203593272199174253808494738019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (90008033025023386371203593272199174253808494738019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 90008033025023386371203593272199174253808494738019 + (160836003272220982042808630920094752962473809940 : Int) * 7) * (90008033025023386371203593272199174253808494738019 : Int) = (13019126435418419035071893384091405360649401629657 : Int) * 7 * 90008033025023386371203593272199174253808494738019 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G004082E2LogY ^ 2) * q11EdgeS003G004082E2LogH4)) = N3.frac (13019126435418419035071893384091405360649401629657) (90008033025023386371203593272199174253808494738019) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (90008033025023386371203593272199174253808494738019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (90008033025023386371203593272199174253808494738019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (13019126435418419035071893384091405360649401629657 : Int) * 90008033025023386371203593272199174253808494738019 = (13019126435418419035071893384091405360649401629657 : Int) * 90008033025023386371203593272199174253808494738019 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G004082E2LogY ^ 2) * q11EdgeS003G004082E2LogH4)) = q11EdgeS003G004082E2LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G004082E2LogY ^ 2) 3 2 q11EdgeS003G004082E2LogH4 q11EdgeS003G004082E2LogH3 q11EdgeS003G004082E2LogH4_exact hBridge32
theorem q11EdgeS003G004082E2LogH2_exact : hsum (q11EdgeS003G004082E2LogY ^ 2) 2 4 = q11EdgeS003G004082E2LogH2 := by
  have hBridge1 : q11EdgeS003G004082E2LogY = N3.frac (-123035750273) (976475877503) := rfl
  have hInt2 : (976475877503 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (976475877503 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (953505139345253861515009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-123035750273 : Int) * (-123035750273 : Int) * (953505139345253861515009 : Int) = (15137795845240019574529 : Int) * 976475877503 * 976475877503 := rfl
  have hBridge6 : (q11EdgeS003G004082E2LogY * q11EdgeS003G004082E2LogY) = N3.frac (15137795845240019574529) (953505139345253861515009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G004082E2LogY ^ 2) = (q11EdgeS003G004082E2LogY * q11EdgeS003G004082E2LogY) := pow_two q11EdgeS003G004082E2LogY
  have hBridge8 : (q11EdgeS003G004082E2LogY ^ 2) = N3.frac (15137795845240019574529) (953505139345253861515009) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G004082E2LogH2 = N3.frac (86808526462030792717851711651839175747248596832132109988587170869732459936) (429115610358585677346924843202224137342552351471083882379099511539457135855) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G004082E2LogH3 = N3.frac (13019126435418419035071893384091405360649401629657) (90008033025023386371203593272199174253808494738019) := rfl
  have hInt19 : (953505139345253861515009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (90008033025023386371203593272199174253808494738019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (85823122071717135469384968640444827468510470294216776475819902307891427171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (15137795845240019574529 : Int) * (13019126435418419035071893384091405360649401629657 : Int) * (85823122071717135469384968640444827468510470294216776475819902307891427171 : Int) = (197080878062731449693348602278869655747625307583066702553453712368206553 : Int) * 953505139345253861515009 * 90008033025023386371203593272199174253808494738019 := rfl
  have hBridge23 : ((q11EdgeS003G004082E2LogY ^ 2) * q11EdgeS003G004082E2LogH3) = N3.frac (197080878062731449693348602278869655747625307583066702553453712368206553) (85823122071717135469384968640444827468510470294216776475819902307891427171) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (85823122071717135469384968640444827468510470294216776475819902307891427171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (429115610358585677346924843202224137342552351471083882379099511539457135855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 85823122071717135469384968640444827468510470294216776475819902307891427171 + (197080878062731449693348602278869655747625307583066702553453712368206553 : Int) * 5) * (429115610358585677346924843202224137342552351471083882379099511539457135855 : Int) = (86808526462030792717851711651839175747248596832132109988587170869732459936 : Int) * 5 * 85823122071717135469384968640444827468510470294216776475819902307891427171 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G004082E2LogY ^ 2) * q11EdgeS003G004082E2LogH3)) = N3.frac (86808526462030792717851711651839175747248596832132109988587170869732459936) (429115610358585677346924843202224137342552351471083882379099511539457135855) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (429115610358585677346924843202224137342552351471083882379099511539457135855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (429115610358585677346924843202224137342552351471083882379099511539457135855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (86808526462030792717851711651839175747248596832132109988587170869732459936 : Int) * 429115610358585677346924843202224137342552351471083882379099511539457135855 = (86808526462030792717851711651839175747248596832132109988587170869732459936 : Int) * 429115610358585677346924843202224137342552351471083882379099511539457135855 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G004082E2LogY ^ 2) * q11EdgeS003G004082E2LogH3)) = q11EdgeS003G004082E2LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G004082E2LogY ^ 2) 2 3 q11EdgeS003G004082E2LogH3 q11EdgeS003G004082E2LogH2 q11EdgeS003G004082E2LogH3_exact hBridge32
theorem q11EdgeS003G004082E2LogH1_exact : hsum (q11EdgeS003G004082E2LogY ^ 2) 1 5 = q11EdgeS003G004082E2LogH1 := by
  have hBridge1 : q11EdgeS003G004082E2LogY = N3.frac (-123035750273) (976475877503) := rfl
  have hInt2 : (976475877503 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (976475877503 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (953505139345253861515009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-123035750273 : Int) * (-123035750273 : Int) * (953505139345253861515009 : Int) = (15137795845240019574529 : Int) * 976475877503 * 976475877503 := rfl
  have hBridge6 : (q11EdgeS003G004082E2LogY * q11EdgeS003G004082E2LogY) = N3.frac (15137795845240019574529) (953505139345253861515009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G004082E2LogY ^ 2) = (q11EdgeS003G004082E2LogY * q11EdgeS003G004082E2LogY) := pow_two q11EdgeS003G004082E2LogY
  have hBridge8 : (q11EdgeS003G004082E2LogY ^ 2) = N3.frac (15137795845240019574529) (953505139345253861515009) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G004082E2LogH1 = N3.frac (137702069701270637241440066239371058148313638170669858760001763368983384642196440500959421336752709) (409163939850186897634760424818580820883115374281857421437214214670287591550352949181364566234547695) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G004082E2LogH2 = N3.frac (86808526462030792717851711651839175747248596832132109988587170869732459936) (429115610358585677346924843202224137342552351471083882379099511539457135855) := rfl
  have hInt19 : (953505139345253861515009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (429115610358585677346924843202224137342552351471083882379099511539457135855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (409163939850186897634760424818580820883115374281857421437214214670287591550352949181364566234547695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (15137795845240019574529 : Int) * (86808526462030792717851711651839175747248596832132109988587170869732459936 : Int) * (409163939850186897634760424818580820883115374281857421437214214670287591550352949181364566234547695 : Int) = (1314089751208338029853257966510784520608513410050718280930358478887520792078790773837899258570144 : Int) * 953505139345253861515009 * 429115610358585677346924843202224137342552351471083882379099511539457135855 := rfl
  have hBridge23 : ((q11EdgeS003G004082E2LogY ^ 2) * q11EdgeS003G004082E2LogH2) = N3.frac (1314089751208338029853257966510784520608513410050718280930358478887520792078790773837899258570144) (409163939850186897634760424818580820883115374281857421437214214670287591550352949181364566234547695) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (409163939850186897634760424818580820883115374281857421437214214670287591550352949181364566234547695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (409163939850186897634760424818580820883115374281857421437214214670287591550352949181364566234547695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 409163939850186897634760424818580820883115374281857421437214214670287591550352949181364566234547695 + (1314089751208338029853257966510784520608513410050718280930358478887520792078790773837899258570144 : Int) * 3) * (409163939850186897634760424818580820883115374281857421437214214670287591550352949181364566234547695 : Int) = (137702069701270637241440066239371058148313638170669858760001763368983384642196440500959421336752709 : Int) * 3 * 409163939850186897634760424818580820883115374281857421437214214670287591550352949181364566234547695 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G004082E2LogY ^ 2) * q11EdgeS003G004082E2LogH2)) = N3.frac (137702069701270637241440066239371058148313638170669858760001763368983384642196440500959421336752709) (409163939850186897634760424818580820883115374281857421437214214670287591550352949181364566234547695) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (409163939850186897634760424818580820883115374281857421437214214670287591550352949181364566234547695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (409163939850186897634760424818580820883115374281857421437214214670287591550352949181364566234547695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (137702069701270637241440066239371058148313638170669858760001763368983384642196440500959421336752709 : Int) * 409163939850186897634760424818580820883115374281857421437214214670287591550352949181364566234547695 = (137702069701270637241440066239371058148313638170669858760001763368983384642196440500959421336752709 : Int) * 409163939850186897634760424818580820883115374281857421437214214670287591550352949181364566234547695 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G004082E2LogY ^ 2) * q11EdgeS003G004082E2LogH2)) = q11EdgeS003G004082E2LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G004082E2LogY ^ 2) 1 4 q11EdgeS003G004082E2LogH2 q11EdgeS003G004082E2LogH1 q11EdgeS003G004082E2LogH2_exact hBridge32
theorem q11EdgeS003G004082E2LogH0_exact : hsum (q11EdgeS003G004082E2LogY ^ 2) 0 6 = q11EdgeS003G004082E2LogH0 := by
  have hBridge1 : q11EdgeS003G004082E2LogY = N3.frac (-123035750273) (976475877503) := rfl
  have hInt2 : (976475877503 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (976475877503 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (953505139345253861515009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-123035750273 : Int) * (-123035750273 : Int) * (953505139345253861515009 : Int) = (15137795845240019574529 : Int) * 976475877503 * 976475877503 := rfl
  have hBridge6 : (q11EdgeS003G004082E2LogY * q11EdgeS003G004082E2LogY) = N3.frac (15137795845240019574529) (953505139345253861515009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G004082E2LogY ^ 2) = (q11EdgeS003G004082E2LogY * q11EdgeS003G004082E2LogY) := pow_two q11EdgeS003G004082E2LogY
  have hBridge8 : (q11EdgeS003G004082E2LogY ^ 2) = N3.frac (15137795845240019574529) (953505139345253861515009) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G004082E2LogH0 = N3.frac (392224425300510373467018344953673910967881435287599102813952726107302064635830193972823734380879912317136047713933237003316) (390139919481905527231182909576657663841484612283496988467136262328195894607152402754517430791505734269117812179288568854255) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G004082E2LogH1 = N3.frac (137702069701270637241440066239371058148313638170669858760001763368983384642196440500959421336752709) (409163939850186897634760424818580820883115374281857421437214214670287591550352949181364566234547695) := rfl
  have hInt19 : (953505139345253861515009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (409163939850186897634760424818580820883115374281857421437214214670287591550352949181364566234547695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (390139919481905527231182909576657663841484612283496988467136262328195894607152402754517430791505734269117812179288568854255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (15137795845240019574529 : Int) * (137702069701270637241440066239371058148313638170669858760001763368983384642196440500959421336752709 : Int) * (390139919481905527231182909576657663841484612283496988467136262328195894607152402754517430791505734269117812179288568854255 : Int) = (2084505818604846235835435377016247126396823004102114346816463779106170028677791218306303589374178048018235534644668149061 : Int) * 953505139345253861515009 * 409163939850186897634760424818580820883115374281857421437214214670287591550352949181364566234547695 := rfl
  have hBridge23 : ((q11EdgeS003G004082E2LogY ^ 2) * q11EdgeS003G004082E2LogH1) = N3.frac (2084505818604846235835435377016247126396823004102114346816463779106170028677791218306303589374178048018235534644668149061) (390139919481905527231182909576657663841484612283496988467136262328195894607152402754517430791505734269117812179288568854255) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (390139919481905527231182909576657663841484612283496988467136262328195894607152402754517430791505734269117812179288568854255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (390139919481905527231182909576657663841484612283496988467136262328195894607152402754517430791505734269117812179288568854255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 390139919481905527231182909576657663841484612283496988467136262328195894607152402754517430791505734269117812179288568854255 + (2084505818604846235835435377016247126396823004102114346816463779106170028677791218306303589374178048018235534644668149061 : Int) * 1) * (390139919481905527231182909576657663841484612283496988467136262328195894607152402754517430791505734269117812179288568854255 : Int) = (392224425300510373467018344953673910967881435287599102813952726107302064635830193972823734380879912317136047713933237003316 : Int) * 1 * 390139919481905527231182909576657663841484612283496988467136262328195894607152402754517430791505734269117812179288568854255 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G004082E2LogY ^ 2) * q11EdgeS003G004082E2LogH1)) = N3.frac (392224425300510373467018344953673910967881435287599102813952726107302064635830193972823734380879912317136047713933237003316) (390139919481905527231182909576657663841484612283496988467136262328195894607152402754517430791505734269117812179288568854255) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (390139919481905527231182909576657663841484612283496988467136262328195894607152402754517430791505734269117812179288568854255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (390139919481905527231182909576657663841484612283496988467136262328195894607152402754517430791505734269117812179288568854255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (392224425300510373467018344953673910967881435287599102813952726107302064635830193972823734380879912317136047713933237003316 : Int) * 390139919481905527231182909576657663841484612283496988467136262328195894607152402754517430791505734269117812179288568854255 = (392224425300510373467018344953673910967881435287599102813952726107302064635830193972823734380879912317136047713933237003316 : Int) * 390139919481905527231182909576657663841484612283496988467136262328195894607152402754517430791505734269117812179288568854255 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G004082E2LogY ^ 2) * q11EdgeS003G004082E2LogH1)) = q11EdgeS003G004082E2LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G004082E2LogY ^ 2) 0 5 q11EdgeS003G004082E2LogH1 q11EdgeS003G004082E2LogH0 q11EdgeS003G004082E2LogH1_exact hBridge32
theorem q11EdgeS003G004082E2LogP0_exact : (q11EdgeS003G004082E2LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G004082E2LogP0 := by
  have hBridge1 : q11EdgeS003G004082E2LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G004082E2LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G004082E2LogP1_exact : (q11EdgeS003G004082E2LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G004082E2LogP1 := by
  have hBridge1 : q11EdgeS003G004082E2LogP1 = N3.frac (15137795845240019574529) (953505139345253861515009) := rfl
  have hBridge2 : q11EdgeS003G004082E2LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G004082E2LogY = N3.frac (-123035750273) (976475877503) := rfl
  have hInt4 : (976475877503 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (976475877503 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (953505139345253861515009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-123035750273 : Int) * (-123035750273 : Int) * (953505139345253861515009 : Int) = (15137795845240019574529 : Int) * 976475877503 * 976475877503 := rfl
  have hBridge8 : (q11EdgeS003G004082E2LogY * q11EdgeS003G004082E2LogY) = N3.frac (15137795845240019574529) (953505139345253861515009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G004082E2LogY ^ 2) = (q11EdgeS003G004082E2LogY * q11EdgeS003G004082E2LogY) := pow_two q11EdgeS003G004082E2LogY
  have hBridge10 : (q11EdgeS003G004082E2LogY ^ 2) = N3.frac (15137795845240019574529) (953505139345253861515009) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (953505139345253861515009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (953505139345253861515009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (15137795845240019574529 : Int) * (953505139345253861515009 : Int) = (15137795845240019574529 : Int) * 1 * 953505139345253861515009 := rfl
  have hBridge15 : (q11EdgeS003G004082E2LogP0 * (q11EdgeS003G004082E2LogY ^ 2)) = N3.frac (15137795845240019574529) (953505139345253861515009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (953505139345253861515009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (953505139345253861515009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (15137795845240019574529 : Int) * 953505139345253861515009 = (15137795845240019574529 : Int) * 953505139345253861515009 := rfl
  have hBridge19 : (q11EdgeS003G004082E2LogP0 * (q11EdgeS003G004082E2LogY ^ 2)) = q11EdgeS003G004082E2LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G004082E2LogY ^ 2) 0 q11EdgeS003G004082E2LogP0 q11EdgeS003G004082E2LogP1 q11EdgeS003G004082E2LogP0_exact hBridge19
theorem q11EdgeS003G004082E2LogP2_exact : (q11EdgeS003G004082E2LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G004082E2LogP2 := by
  have hBridge1 : q11EdgeS003G004082E2LogP2 = N3.frac (229152863052165998661105137460167082185571841) (909172050757811983547511043153527012664732270081) := rfl
  have hBridge2 : q11EdgeS003G004082E2LogP1 = N3.frac (15137795845240019574529) (953505139345253861515009) := rfl
  have hBridge3 : q11EdgeS003G004082E2LogY = N3.frac (-123035750273) (976475877503) := rfl
  have hInt4 : (976475877503 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (976475877503 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (953505139345253861515009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-123035750273 : Int) * (-123035750273 : Int) * (953505139345253861515009 : Int) = (15137795845240019574529 : Int) * 976475877503 * 976475877503 := rfl
  have hBridge8 : (q11EdgeS003G004082E2LogY * q11EdgeS003G004082E2LogY) = N3.frac (15137795845240019574529) (953505139345253861515009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G004082E2LogY ^ 2) = (q11EdgeS003G004082E2LogY * q11EdgeS003G004082E2LogY) := pow_two q11EdgeS003G004082E2LogY
  have hBridge10 : (q11EdgeS003G004082E2LogY ^ 2) = N3.frac (15137795845240019574529) (953505139345253861515009) := hBridge9.trans hBridge8
  have hInt11 : (953505139345253861515009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (953505139345253861515009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (909172050757811983547511043153527012664732270081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (15137795845240019574529 : Int) * (15137795845240019574529 : Int) * (909172050757811983547511043153527012664732270081 : Int) = (229152863052165998661105137460167082185571841 : Int) * 953505139345253861515009 * 953505139345253861515009 := rfl
  have hBridge15 : (q11EdgeS003G004082E2LogP1 * (q11EdgeS003G004082E2LogY ^ 2)) = N3.frac (229152863052165998661105137460167082185571841) (909172050757811983547511043153527012664732270081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (909172050757811983547511043153527012664732270081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (909172050757811983547511043153527012664732270081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (229152863052165998661105137460167082185571841 : Int) * 909172050757811983547511043153527012664732270081 = (229152863052165998661105137460167082185571841 : Int) * 909172050757811983547511043153527012664732270081 := rfl
  have hBridge19 : (q11EdgeS003G004082E2LogP1 * (q11EdgeS003G004082E2LogY ^ 2)) = q11EdgeS003G004082E2LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G004082E2LogY ^ 2) 1 q11EdgeS003G004082E2LogP1 q11EdgeS003G004082E2LogP2 q11EdgeS003G004082E2LogP1_exact hBridge19
theorem q11EdgeS003G004082E2LogP3_exact : (q11EdgeS003G004082E2LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G004082E2LogP3 := by
  have hBridge1 : q11EdgeS003G004082E2LogP3 = N3.frac (3468869258235933645474236000283189948468648296390232973699383237889) (866900222946637732013989582226715428974853235295118954301211134423145729) := rfl
  have hBridge2 : q11EdgeS003G004082E2LogP2 = N3.frac (229152863052165998661105137460167082185571841) (909172050757811983547511043153527012664732270081) := rfl
  have hBridge3 : q11EdgeS003G004082E2LogY = N3.frac (-123035750273) (976475877503) := rfl
  have hInt4 : (976475877503 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (976475877503 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (953505139345253861515009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-123035750273 : Int) * (-123035750273 : Int) * (953505139345253861515009 : Int) = (15137795845240019574529 : Int) * 976475877503 * 976475877503 := rfl
  have hBridge8 : (q11EdgeS003G004082E2LogY * q11EdgeS003G004082E2LogY) = N3.frac (15137795845240019574529) (953505139345253861515009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G004082E2LogY ^ 2) = (q11EdgeS003G004082E2LogY * q11EdgeS003G004082E2LogY) := pow_two q11EdgeS003G004082E2LogY
  have hBridge10 : (q11EdgeS003G004082E2LogY ^ 2) = N3.frac (15137795845240019574529) (953505139345253861515009) := hBridge9.trans hBridge8
  have hInt11 : (909172050757811983547511043153527012664732270081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (953505139345253861515009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (866900222946637732013989582226715428974853235295118954301211134423145729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (229152863052165998661105137460167082185571841 : Int) * (15137795845240019574529 : Int) * (866900222946637732013989582226715428974853235295118954301211134423145729 : Int) = (3468869258235933645474236000283189948468648296390232973699383237889 : Int) * 909172050757811983547511043153527012664732270081 * 953505139345253861515009 := rfl
  have hBridge15 : (q11EdgeS003G004082E2LogP2 * (q11EdgeS003G004082E2LogY ^ 2)) = N3.frac (3468869258235933645474236000283189948468648296390232973699383237889) (866900222946637732013989582226715428974853235295118954301211134423145729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (866900222946637732013989582226715428974853235295118954301211134423145729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (866900222946637732013989582226715428974853235295118954301211134423145729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3468869258235933645474236000283189948468648296390232973699383237889 : Int) * 866900222946637732013989582226715428974853235295118954301211134423145729 = (3468869258235933645474236000283189948468648296390232973699383237889 : Int) * 866900222946637732013989582226715428974853235295118954301211134423145729 := rfl
  have hBridge19 : (q11EdgeS003G004082E2LogP2 * (q11EdgeS003G004082E2LogY ^ 2)) = q11EdgeS003G004082E2LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G004082E2LogY ^ 2) 2 q11EdgeS003G004082E2LogP2 q11EdgeS003G004082E2LogP3 q11EdgeS003G004082E2LogP2_exact hBridge19
theorem q11EdgeS003G004082E2LogP4_exact : (q11EdgeS003G004082E2LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G004082E2LogP4 := by
  have hBridge1 : q11EdgeS003G004082E2LogP4 = N3.frac (52511034645004744891614109402322093676493774268804731607043842262477263183112832172129281) (826593817879165449767192777411274385622455301579509942297402453879368871818894846831039527746561) := rfl
  have hBridge2 : q11EdgeS003G004082E2LogP3 = N3.frac (3468869258235933645474236000283189948468648296390232973699383237889) (866900222946637732013989582226715428974853235295118954301211134423145729) := rfl
  have hBridge3 : q11EdgeS003G004082E2LogY = N3.frac (-123035750273) (976475877503) := rfl
  have hInt4 : (976475877503 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (976475877503 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (953505139345253861515009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-123035750273 : Int) * (-123035750273 : Int) * (953505139345253861515009 : Int) = (15137795845240019574529 : Int) * 976475877503 * 976475877503 := rfl
  have hBridge8 : (q11EdgeS003G004082E2LogY * q11EdgeS003G004082E2LogY) = N3.frac (15137795845240019574529) (953505139345253861515009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G004082E2LogY ^ 2) = (q11EdgeS003G004082E2LogY * q11EdgeS003G004082E2LogY) := pow_two q11EdgeS003G004082E2LogY
  have hBridge10 : (q11EdgeS003G004082E2LogY ^ 2) = N3.frac (15137795845240019574529) (953505139345253861515009) := hBridge9.trans hBridge8
  have hInt11 : (866900222946637732013989582226715428974853235295118954301211134423145729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (953505139345253861515009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (826593817879165449767192777411274385622455301579509942297402453879368871818894846831039527746561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3468869258235933645474236000283189948468648296390232973699383237889 : Int) * (15137795845240019574529 : Int) * (826593817879165449767192777411274385622455301579509942297402453879368871818894846831039527746561 : Int) = (52511034645004744891614109402322093676493774268804731607043842262477263183112832172129281 : Int) * 866900222946637732013989582226715428974853235295118954301211134423145729 * 953505139345253861515009 := rfl
  have hBridge15 : (q11EdgeS003G004082E2LogP3 * (q11EdgeS003G004082E2LogY ^ 2)) = N3.frac (52511034645004744891614109402322093676493774268804731607043842262477263183112832172129281) (826593817879165449767192777411274385622455301579509942297402453879368871818894846831039527746561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (826593817879165449767192777411274385622455301579509942297402453879368871818894846831039527746561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (826593817879165449767192777411274385622455301579509942297402453879368871818894846831039527746561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (52511034645004744891614109402322093676493774268804731607043842262477263183112832172129281 : Int) * 826593817879165449767192777411274385622455301579509942297402453879368871818894846831039527746561 = (52511034645004744891614109402322093676493774268804731607043842262477263183112832172129281 : Int) * 826593817879165449767192777411274385622455301579509942297402453879368871818894846831039527746561 := rfl
  have hBridge19 : (q11EdgeS003G004082E2LogP3 * (q11EdgeS003G004082E2LogY ^ 2)) = q11EdgeS003G004082E2LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G004082E2LogY ^ 2) 3 q11EdgeS003G004082E2LogP3 q11EdgeS003G004082E2LogP4 q11EdgeS003G004082E2LogP3_exact hBridge19
theorem q11EdgeS003G004082E2LogP5_exact : (q11EdgeS003G004082E2LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G004082E2LogP5 := by
  have hBridge1 : q11EdgeS003G004082E2LogP5 = N3.frac (794901322078407553419132658077918227766526837703528696305964327891468415459586086472188052920392097917602683649) (788161453498799044911480625407389219881787095522216138317446994602415948701317985362661476346476230846702650867249634049) := rfl
  have hBridge2 : q11EdgeS003G004082E2LogP4 = N3.frac (52511034645004744891614109402322093676493774268804731607043842262477263183112832172129281) (826593817879165449767192777411274385622455301579509942297402453879368871818894846831039527746561) := rfl
  have hBridge3 : q11EdgeS003G004082E2LogY = N3.frac (-123035750273) (976475877503) := rfl
  have hInt4 : (976475877503 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (976475877503 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (953505139345253861515009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-123035750273 : Int) * (-123035750273 : Int) * (953505139345253861515009 : Int) = (15137795845240019574529 : Int) * 976475877503 * 976475877503 := rfl
  have hBridge8 : (q11EdgeS003G004082E2LogY * q11EdgeS003G004082E2LogY) = N3.frac (15137795845240019574529) (953505139345253861515009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G004082E2LogY ^ 2) = (q11EdgeS003G004082E2LogY * q11EdgeS003G004082E2LogY) := pow_two q11EdgeS003G004082E2LogY
  have hBridge10 : (q11EdgeS003G004082E2LogY ^ 2) = N3.frac (15137795845240019574529) (953505139345253861515009) := hBridge9.trans hBridge8
  have hInt11 : (826593817879165449767192777411274385622455301579509942297402453879368871818894846831039527746561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (953505139345253861515009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (788161453498799044911480625407389219881787095522216138317446994602415948701317985362661476346476230846702650867249634049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (52511034645004744891614109402322093676493774268804731607043842262477263183112832172129281 : Int) * (15137795845240019574529 : Int) * (788161453498799044911480625407389219881787095522216138317446994602415948701317985362661476346476230846702650867249634049 : Int) = (794901322078407553419132658077918227766526837703528696305964327891468415459586086472188052920392097917602683649 : Int) * 826593817879165449767192777411274385622455301579509942297402453879368871818894846831039527746561 * 953505139345253861515009 := rfl
  have hBridge15 : (q11EdgeS003G004082E2LogP4 * (q11EdgeS003G004082E2LogY ^ 2)) = N3.frac (794901322078407553419132658077918227766526837703528696305964327891468415459586086472188052920392097917602683649) (788161453498799044911480625407389219881787095522216138317446994602415948701317985362661476346476230846702650867249634049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (788161453498799044911480625407389219881787095522216138317446994602415948701317985362661476346476230846702650867249634049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (788161453498799044911480625407389219881787095522216138317446994602415948701317985362661476346476230846702650867249634049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (794901322078407553419132658077918227766526837703528696305964327891468415459586086472188052920392097917602683649 : Int) * 788161453498799044911480625407389219881787095522216138317446994602415948701317985362661476346476230846702650867249634049 = (794901322078407553419132658077918227766526837703528696305964327891468415459586086472188052920392097917602683649 : Int) * 788161453498799044911480625407389219881787095522216138317446994602415948701317985362661476346476230846702650867249634049 := rfl
  have hBridge19 : (q11EdgeS003G004082E2LogP4 * (q11EdgeS003G004082E2LogY ^ 2)) = q11EdgeS003G004082E2LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G004082E2LogY ^ 2) 4 q11EdgeS003G004082E2LogP4 q11EdgeS003G004082E2LogP5 q11EdgeS003G004082E2LogP4_exact hBridge19
theorem q11EdgeS003G004082E2LogP6_exact : (q11EdgeS003G004082E2LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G004082E2LogP6 := by
  have hBridge1 : q11EdgeS003G004082E2LogP6 = N3.frac (12033053930734316503482560869905236294333964361828041526312354444602987802478417721986150674026454394681548504152718341434101565176321) (751515996544930204969131147548643676199897519588716049605540746021918498630327400576728101973609464921901315523119099364573297937745679970941441) := rfl
  have hBridge2 : q11EdgeS003G004082E2LogP5 = N3.frac (794901322078407553419132658077918227766526837703528696305964327891468415459586086472188052920392097917602683649) (788161453498799044911480625407389219881787095522216138317446994602415948701317985362661476346476230846702650867249634049) := rfl
  have hBridge3 : q11EdgeS003G004082E2LogY = N3.frac (-123035750273) (976475877503) := rfl
  have hInt4 : (976475877503 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (976475877503 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (953505139345253861515009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-123035750273 : Int) * (-123035750273 : Int) * (953505139345253861515009 : Int) = (15137795845240019574529 : Int) * 976475877503 * 976475877503 := rfl
  have hBridge8 : (q11EdgeS003G004082E2LogY * q11EdgeS003G004082E2LogY) = N3.frac (15137795845240019574529) (953505139345253861515009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G004082E2LogY ^ 2) = (q11EdgeS003G004082E2LogY * q11EdgeS003G004082E2LogY) := pow_two q11EdgeS003G004082E2LogY
  have hBridge10 : (q11EdgeS003G004082E2LogY ^ 2) = N3.frac (15137795845240019574529) (953505139345253861515009) := hBridge9.trans hBridge8
  have hInt11 : (788161453498799044911480625407389219881787095522216138317446994602415948701317985362661476346476230846702650867249634049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (953505139345253861515009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (751515996544930204969131147548643676199897519588716049605540746021918498630327400576728101973609464921901315523119099364573297937745679970941441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (794901322078407553419132658077918227766526837703528696305964327891468415459586086472188052920392097917602683649 : Int) * (15137795845240019574529 : Int) * (751515996544930204969131147548643676199897519588716049605540746021918498630327400576728101973609464921901315523119099364573297937745679970941441 : Int) = (12033053930734316503482560869905236294333964361828041526312354444602987802478417721986150674026454394681548504152718341434101565176321 : Int) * 788161453498799044911480625407389219881787095522216138317446994602415948701317985362661476346476230846702650867249634049 * 953505139345253861515009 := rfl
  have hBridge15 : (q11EdgeS003G004082E2LogP5 * (q11EdgeS003G004082E2LogY ^ 2)) = N3.frac (12033053930734316503482560869905236294333964361828041526312354444602987802478417721986150674026454394681548504152718341434101565176321) (751515996544930204969131147548643676199897519588716049605540746021918498630327400576728101973609464921901315523119099364573297937745679970941441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (751515996544930204969131147548643676199897519588716049605540746021918498630327400576728101973609464921901315523119099364573297937745679970941441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (751515996544930204969131147548643676199897519588716049605540746021918498630327400576728101973609464921901315523119099364573297937745679970941441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (12033053930734316503482560869905236294333964361828041526312354444602987802478417721986150674026454394681548504152718341434101565176321 : Int) * 751515996544930204969131147548643676199897519588716049605540746021918498630327400576728101973609464921901315523119099364573297937745679970941441 = (12033053930734316503482560869905236294333964361828041526312354444602987802478417721986150674026454394681548504152718341434101565176321 : Int) * 751515996544930204969131147548643676199897519588716049605540746021918498630327400576728101973609464921901315523119099364573297937745679970941441 := rfl
  have hBridge19 : (q11EdgeS003G004082E2LogP5 * (q11EdgeS003G004082E2LogY ^ 2)) = q11EdgeS003G004082E2LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G004082E2LogY ^ 2) 5 q11EdgeS003G004082E2LogP5 q11EdgeS003G004082E2LogP6 q11EdgeS003G004082E2LogP5_exact hBridge19
def q11EdgeS003G004082E2LogPositive : QI := ⟨((-901401818673 : Rat) / 549755813888), ((-901401818667 : Rat) / 549755813888)⟩
theorem q11EdgeS003G004082E2LogPositive_exact : logPos q11EdgeS003G004082E2LogArgument q11EdgeS003G004082E2LogK = q11EdgeS003G004082E2LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G004082E2LogArgument q11EdgeS003G004082E2LogK q11EdgeS003G004082E2LogDown q11EdgeS003G004082E2LogUp q11EdgeS003G004082E2LogY q11EdgeS003G004082E2LogH0 q11EdgeS003G004082E2LogP6 q11EdgeS003G004082E2LogPositive
    q11EdgeS003G004082E2LogDown_exact q11EdgeS003G004082E2LogUp_exact q11EdgeS003G004082E2LogY_exact q11EdgeS003G004082E2LogH0_exact q11EdgeS003G004082E2LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G004082E2LogDown = N3.frac (426720063615) (549755813888) := rfl
  have hBridge5 : q11EdgeS003G004082E2LogUp = N3.frac (853440127231) (1099511627776) := rfl
  have hBridge6 : q11EdgeS003G004082E2LogY = N3.frac (-123035750273) (976475877503) := rfl
  have hBridge7 : q11EdgeS003G004082E2LogH0 = N3.frac (392224425300510373467018344953673910967881435287599102813952726107302064635830193972823734380879912317136047713933237003316) (390139919481905527231182909576657663841484612283496988467136262328195894607152402754517430791505734269117812179288568854255) := rfl
  have hBridge8 : q11EdgeS003G004082E2LogP6 = N3.frac (12033053930734316503482560869905236294333964361828041526312354444602987802478417721986150674026454394681548504152718341434101565176321) (751515996544930204969131147548643676199897519588716049605540746021918498630327400576728101973609464921901315523119099364573297937745679970941441) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (426720063615 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 426720063614 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G004082E2LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (976475877503 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 976475877502 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-123035750273 : Int) * 1 < (0 : Int) * 976475877503 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 123035750272 rfl
  have hBridge16 : q11EdgeS003G004082E2LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS003G004082E2LogY) = N3.frac (123035750273) (976475877503) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-123035750273) (976475877503))
  have hInt18 : (976475877503 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (390139919481905527231182909576657663841484612283496988467136262328195894607152402754517430791505734269117812179288568854255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (380962220225043464833615193573563494545443680673799454418904752634396687965401247939772282529444633709093154001458346034215686440325265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-123035750273 : Int) * (392224425300510373467018344953673910967881435287599102813952726107302064635830193972823734380879912317136047713933237003316 : Int) * (380962220225043464833615193573563494545443680673799454418904752634396687965401247939772282529444633709093154001458346034215686440325265 : Int) = (-48257626442244537289334034291629993063719495995917853147556339189365584226311308433673490731933225157853287545097702290534510248905268 : Int) * 976475877503 * 390139919481905527231182909576657663841484612283496988467136262328195894607152402754517430791505734269117812179288568854255 := rfl
  have hBridge22 : (q11EdgeS003G004082E2LogY * q11EdgeS003G004082E2LogH0) = N3.frac (-48257626442244537289334034291629993063719495995917853147556339189365584226311308433673490731933225157853287545097702290534510248905268) (380962220225043464833615193573563494545443680673799454418904752634396687965401247939772282529444633709093154001458346034215686440325265) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (380962220225043464833615193573563494545443680673799454418904752634396687965401247939772282529444633709093154001458346034215686440325265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (380962220225043464833615193573563494545443680673799454418904752634396687965401247939772282529444633709093154001458346034215686440325265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-48257626442244537289334034291629993063719495995917853147556339189365584226311308433673490731933225157853287545097702290534510248905268 : Int) * (380962220225043464833615193573563494545443680673799454418904752634396687965401247939772282529444633709093154001458346034215686440325265 : Int) = (-96515252884489074578668068583259986127438991991835706295112678378731168452622616867346981463866450315706575090195404581069020497810536 : Int) * 1 * 380962220225043464833615193573563494545443680673799454418904752634396687965401247939772282529444633709093154001458346034215686440325265 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS003G004082E2LogY * q11EdgeS003G004082E2LogH0)) = N3.frac (-96515252884489074578668068583259986127438991991835706295112678378731168452622616867346981463866450315706575090195404581069020497810536) (380962220225043464833615193573563494545443680673799454418904752634396687965401247939772282529444633709093154001458346034215686440325265) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (976475877503 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (751515996544930204969131147548643676199897519588716049605540746021918498630327400576728101973609464921901315523119099364573297937745679970941441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (733837242183752238063121988330051201094766726879064636195670076982574122421597252086345561655319968407839884438607798035600760814922873115272455141502301823 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (123035750273 : Int) * (12033053930734316503482560869905236294333964361828041526312354444602987802478417721986150674026454394681548504152718341434101565176321 : Int) * (733837242183752238063121988330051201094766726879064636195670076982574122421597252086345561655319968407839884438607798035600760814922873115272455141502301823 : Int) = (1480495818443368404833822894000182293884729564083956731000040600040834819895399653314465575894069470299662381117870557310792868859152263768885633 : Int) * 976475877503 * 751515996544930204969131147548643676199897519588716049605540746021918498630327400576728101973609464921901315523119099364573297937745679970941441 := rfl
  have hBridge32 : ((-q11EdgeS003G004082E2LogY) * q11EdgeS003G004082E2LogP6) = N3.frac (1480495818443368404833822894000182293884729564083956731000040600040834819895399653314465575894069470299662381117870557310792868859152263768885633) (733837242183752238063121988330051201094766726879064636195670076982574122421597252086345561655319968407839884438607798035600760814922873115272455141502301823) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (976475877503 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (976475877503 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (953505139345253861515009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-123035750273 : Int) * (-123035750273 : Int) * (953505139345253861515009 : Int) = (15137795845240019574529 : Int) * 976475877503 * 976475877503 := rfl
  have hBridge37 : (q11EdgeS003G004082E2LogY * q11EdgeS003G004082E2LogY) = N3.frac (15137795845240019574529) (953505139345253861515009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS003G004082E2LogY ^ 2) = (q11EdgeS003G004082E2LogY * q11EdgeS003G004082E2LogY) := pow_two q11EdgeS003G004082E2LogY
  have hBridge39 : (q11EdgeS003G004082E2LogY ^ 2) = N3.frac (15137795845240019574529) (953505139345253861515009) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (953505139345253861515009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (953505139345253861515009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 953505139345253861515009 - (15137795845240019574529 : Int) * 1) * (953505139345253861515009 : Int) = (938367343500013841940480 : Int) * 1 * 953505139345253861515009 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS003G004082E2LogY ^ 2)) = N3.frac (938367343500013841940480) (953505139345253861515009) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (733837242183752238063121988330051201094766726879064636195670076982574122421597252086345561655319968407839884438607798035600760814922873115272455141502301823 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (953505139345253861515009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (722186881952406629342086146260017551676358374963895925112929429833145393462353016935322203976686306089882466728994181743642823133931303134462054192707010560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (938367343500013841940480 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1480495818443368404833822894000182293884729564083956731000040600040834819895399653314465575894069470299662381117870557310792868859152263768885633 : Int) * 953505139345253861515009 * (722186881952406629342086146260017551676358374963895925112929429833145393462353016935322203976686306089882466728994181743642823133931303134462054192707010560 : Int) = (1480495818443368404833822894000182293884729564083956731000040600040834819895399653314465575894069470299662381117870557310792868859152263768885633 : Int) * 733837242183752238063121988330051201094766726879064636195670076982574122421597252086345561655319968407839884438607798035600760814922873115272455141502301823 * (938367343500013841940480 : Int) := rfl
  have hBridge50 : (((-q11EdgeS003G004082E2LogY) * q11EdgeS003G004082E2LogP6) / ((1 : Rat) - (q11EdgeS003G004082E2LogY ^ 2))) = N3.frac (1480495818443368404833822894000182293884729564083956731000040600040834819895399653314465575894069470299662381117870557310792868859152263768885633) (722186881952406629342086146260017551676358374963895925112929429833145393462353016935322203976686306089882466728994181743642823133931303134462054192707010560) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (722186881952406629342086146260017551676358374963895925112929429833145393462353016935322203976686306089882466728994181743642823133931303134462054192707010560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (361093440976203314671043073130008775838179187481947962556464714916572696731176508467661101988343153044941233364497090871821411566965651567231027096353505280 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (1480495818443368404833822894000182293884729564083956731000040600040834819895399653314465575894069470299662381117870557310792868859152263768885633 : Int) * (361093440976203314671043073130008775838179187481947962556464714916572696731176508467661101988343153044941233364497090871821411566965651567231027096353505280 : Int) = (1480495818443368404833822894000182293884729564083956731000040600040834819895399653314465575894069470299662381117870557310792868859152263768885633 : Int) * 1 * 722186881952406629342086146260017551676358374963895925112929429833145393462353016935322203976686306089882466728994181743642823133931303134462054192707010560 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS003G004082E2LogY) * q11EdgeS003G004082E2LogP6) / ((1 : Rat) - (q11EdgeS003G004082E2LogY ^ 2)))) = N3.frac (1480495818443368404833822894000182293884729564083956731000040600040834819895399653314465575894069470299662381117870557310792868859152263768885633) (361093440976203314671043073130008775838179187481947962556464714916572696731176508467661101988343153044941233364497090871821411566965651567231027096353505280) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (-2 : Rat) = N3.frac (-2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (-2 : Int)
  have hBridge61 : (q11EdgeS003G004082E2LogK : Rat) = (-2 : Rat) := by simp only [q11EdgeS003G004082E2LogK, Int.cast_ofNat, Int.cast_neg]
  have hBridge62 : (q11EdgeS003G004082E2LogK : Rat) = N3.frac (-2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (-2 : Int) * 1 < (0 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1 rfl
  have hBridge66 : (q11EdgeS003G004082E2LogK : Rat) < (0 : Rat) := by simpa only [hBridge62, hBridge1] using N3.lt hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((853440127231 : Int) * 549755813888 - (426720063615 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge71 : (q11EdgeS003G004082E2LogUp - q11EdgeS003G004082E2LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (853440127230 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (426720063615 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 549755813888 * (853440127230 : Int) = (1 : Int) * 1099511627776 * (426720063615 : Int) := rfl
  have hBridge77 : ((q11EdgeS003G004082E2LogUp - q11EdgeS003G004082E2LogDown) / q11EdgeS003G004082E2LogDown) = N3.frac (1) (853440127230) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (380962220225043464833615193573563494545443680673799454418904752634396687965401247939772282529444633709093154001458346034215686440325265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (361093440976203314671043073130008775838179187481947962556464714916572696731176508467661101988343153044941233364497090871821411566965651567231027096353505280 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (2383216710442941876828884282658057920531982637380856552872667118449379798425764955886563273123064810096612140205680799754021316341973300343724778835933134848 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-96515252884489074578668068583259986127438991991835706295112678378731168452622616867346981463866450315706575090195404581069020497810536 : Int) * 361093440976203314671043073130008775838179187481947962556464714916572696731176508467661101988343153044941233364497090871821411566965651567231027096353505280 - (1480495818443368404833822894000182293884729564083956731000040600040834819895399653314465575894069470299662381117870557310792868859152263768885633 : Int) * 380962220225043464833615193573563494545443680673799454418904752634396687965401247939772282529444633709093154001458346034215686440325265) * (2383216710442941876828884282658057920531982637380856552872667118449379798425764955886563273123064810096612140205680799754021316341973300343724778835933134848 : Int) = (-603778409719438347238686075010803297478633105915299128728374735957349128977252858995058444011573352017549163140950262250491347612246572330121195563605504493 : Int) * 380962220225043464833615193573563494545443680673799454418904752634396687965401247939772282529444633709093154001458346034215686440325265 * 361093440976203314671043073130008775838179187481947962556464714916572696731176508467661101988343153044941233364497090871821411566965651567231027096353505280 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS003G004082E2LogY * q11EdgeS003G004082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS003G004082E2LogY) * q11EdgeS003G004082E2LogP6) / ((1 : Rat) - (q11EdgeS003G004082E2LogY ^ 2))))) = N3.frac (-603778409719438347238686075010803297478633105915299128728374735957349128977252858995058444011573352017549163140950262250491347612246572330121195563605504493) (2383216710442941876828884282658057920531982637380856552872667118449379798425764955886563273123064810096612140205680799754021316341973300343724778835933134848) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (-2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (-346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS003G004082E2LogK : Rat) * L2.hi) = N3.frac (-346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (2383216710442941876828884282658057920531982637380856552872667118449379798425764955886563273123064810096612140205680799754021316341973300343724778835933134848 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (1136406283589812220014993802384404144540778464022091175495465811943712138378984907096177708207638173149400777914848708989153536005961084529745473306624000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-603778409719438347238686075010803297478633105915299128728374735957349128977252858995058444011573352017549163140950262250491347612246572330121195563605504493 : Int) * 250000000000000000000 + (-346573590279972654709 : Int) * 2383216710442941876828884282658057920531982637380856552872667118449379798425764955886563273123064810096612140205680799754021316341973300343724778835933134848) * (1136406283589812220014993802384404144540778464022091175495465811943712138378984907096177708207638173149400777914848708989153536005961084529745473306624000000000000000000000 : Int) = (-1863297603956787018572151872283264784741790420217895072007775207346674548064676547634924299421168932497030432119200032020469070880944403841476782312121490836020589532110289 : Int) * 2383216710442941876828884282658057920531982637380856552872667118449379798425764955886563273123064810096612140205680799754021316341973300343724778835933134848 * 250000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS003G004082E2LogY * q11EdgeS003G004082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS003G004082E2LogY) * q11EdgeS003G004082E2LogP6) / ((1 : Rat) - (q11EdgeS003G004082E2LogY ^ 2))))) + ((q11EdgeS003G004082E2LogK : Rat) * L2.hi)) = N3.frac (-1863297603956787018572151872283264784741790420217895072007775207346674548064676547634924299421168932497030432119200032020469070880944403841476782312121490836020589532110289) (1136406283589812220014993802384404144540778464022091175495465811943712138378984907096177708207638173149400777914848708989153536005961084529745473306624000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (380962220225043464833615193573563494545443680673799454418904752634396687965401247939772282529444633709093154001458346034215686440325265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (361093440976203314671043073130008775838179187481947962556464714916572696731176508467661101988343153044941233364497090871821411566965651567231027096353505280 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (11916083552214709384144421413290289602659913186904282764363335592246898992128824779432816365615324050483060701028403998770106581709866501718623894179665674240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-96515252884489074578668068583259986127438991991835706295112678378731168452622616867346981463866450315706575090195404581069020497810536 : Int) * 361093440976203314671043073130008775838179187481947962556464714916572696731176508467661101988343153044941233364497090871821411566965651567231027096353505280 + (1480495818443368404833822894000182293884729564083956731000040600040834819895399653314465575894069470299662381117870557310792868859152263768885633 : Int) * 380962220225043464833615193573563494545443680673799454418904752634396687965401247939772282529444633709093154001458346034215686440325265) * (11916083552214709384144421413290289602659913186904282764363335592246898992128824779432816365615324050483060701028403998770106581709866501718623894179665674240 : Int) = (-3018892048499479012176168060334984176389153498180103492412332535540742965283569196862195842939112032078737230664973594098677281278720532305901928409281070687 : Int) * 380962220225043464833615193573563494545443680673799454418904752634396687965401247939772282529444633709093154001458346034215686440325265 * 361093440976203314671043073130008775838179187481947962556464714916572696731176508467661101988343153044941233364497090871821411566965651567231027096353505280 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS003G004082E2LogY * q11EdgeS003G004082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS003G004082E2LogY) * q11EdgeS003G004082E2LogP6) / ((1 : Rat) - (q11EdgeS003G004082E2LogY ^ 2))))) = N3.frac (-3018892048499479012176168060334984176389153498180103492412332535540742965283569196862195842939112032078737230664973594098677281278720532305901928409281070687) (11916083552214709384144421413290289602659913186904282764363335592246898992128824779432816365615324050483060701028403998770106581709866501718623894179665674240) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (11916083552214709384144421413290289602659913186904282764363335592246898992128824779432816365615324050483060701028403998770106581709866501718623894179665674240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (853440127230 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (11916083552214709384144421413290289602659913186904282764363335592246898992128824779432816365615324050483060701028403998770106581709866501718623894179665674240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-3018892048499479012176168060334984176389153498180103492412332535540742965283569196862195842939112032078737230664973594098677281278720532305901928409281070687 : Int) * 853440127230 + (1 : Int) * 11916083552214709384144421413290289602659913186904282764363335592246898992128824779432816365615324050483060701028403998770106581709866501718623894179665674240) * (11916083552214709384144421413290289602659913186904282764363335592246898992128824779432816365615324050483060701028403998770106581709866501718623894179665674240 : Int) = (-3018892048485516599146808176032998867906191027103818436460939802520652609258364259309111127082737339119580009469681824291711904147855826852919420302379451999 : Int) * 11916083552214709384144421413290289602659913186904282764363335592246898992128824779432816365615324050483060701028403998770106581709866501718623894179665674240 * 853440127230 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS003G004082E2LogY * q11EdgeS003G004082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS003G004082E2LogY) * q11EdgeS003G004082E2LogP6) / ((1 : Rat) - (q11EdgeS003G004082E2LogY ^ 2))))) + ((q11EdgeS003G004082E2LogUp - q11EdgeS003G004082E2LogDown) / q11EdgeS003G004082E2LogDown)) = N3.frac (-3018892048485516599146808176032998867906191027103818436460939802520652609258364259309111127082737339119580009469681824291711904147855826852919420302379451999) (11916083552214709384144421413290289602659913186904282764363335592246898992128824779432816365615324050483060701028403998770106581709866501718623894179665674240) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (-2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (-693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS003G004082E2LogK : Rat) * L2.lo) = N3.frac (-693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (11916083552214709384144421413290289602659913186904282764363335592246898992128824779432816365615324050483060701028403998770106581709866501718623894179665674240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (1136406283589812220014993802384404144540778464022091175495465811943712138378984907096177708207638173149400777914848708989153536005961084529745473306624000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-3018892048485516599146808176032998867906191027103818436460939802520652609258364259309111127082737339119580009469681824291711904147855826852919420302379451999 : Int) * 500000000000000000000 + (-693147180559945309417 : Int) * 11916083552214709384144421413290289602659913186904282764363335592246898992128824779432816365615324050483060701028403998770106581709866501718623894179665674240) * (1136406283589812220014993802384404144540778464022091175495465811943712138378984907096177708207638173149400777914848708989153536005961084529745473306624000000000000000000000 : Int) = (-1863297603946136847571627888697387648677712723865960850131034398512608004375270466735621350377953460225394285672371176976894646584047102854688340589340518978049660597215791 : Int) * 11916083552214709384144421413290289602659913186904282764363335592246898992128824779432816365615324050483060701028403998770106581709866501718623894179665674240 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS003G004082E2LogY * q11EdgeS003G004082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS003G004082E2LogY) * q11EdgeS003G004082E2LogP6) / ((1 : Rat) - (q11EdgeS003G004082E2LogY ^ 2))))) + ((q11EdgeS003G004082E2LogUp - q11EdgeS003G004082E2LogDown) / q11EdgeS003G004082E2LogDown)) + ((q11EdgeS003G004082E2LogK : Rat) * L2.lo)) = N3.frac (-1863297603946136847571627888697387648677712723865960850131034398512608004375270466735621350377953460225394285672371176976894646584047102854688340589340518978049660597215791) (1136406283589812220014993802384404144540778464022091175495465811943712138378984907096177708207638173149400777914848708989153536005961084529745473306624000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (1136406283589812220014993802384404144540778464022091175495465811943712138378984907096177708207638173149400777914848708989153536005961084529745473306624000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (-1802803637346 : Int) * 1136406283589812220014993802384404144540778464022091175495465811943712138378984907096177708207638173149400777914848708989153536005961084529745473306624000000000000000000000 ≤ (-1863297603956787018572151872283264784741790420217895072007775207346674548064676547634924299421168932497030432119200032020469070880944403841476782312121490836020589532110289 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 915987358937401198992398245928710974988096852836938744675407000104013343217439567226469211128079999620897559160971297834716560852064825048591870595038509298269921252212736 rfl
  have hInt115 : (-1863297603956787018572151872283264784741790420217895072007775207346674548064676547634924299421168932497030432119200032020469070880944403841476782312121490836020589532110289 : Int) * 1099511627776 < ((-1802803637346 : Int)+1) * 1136406283589812220014993802384404144540778464022091175495465811943712138378984907096177708207638173149400777914848708989153536005961084529745473306624000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 220418924652411021022595556455693169552681611185152430820058811839698795161545339869708497079558173528503218753877411154436975153896259481153602711585490701730078747787263 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS003G004082E2LogY * q11EdgeS003G004082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS003G004082E2LogY) * q11EdgeS003G004082E2LogP6) / ((1 : Rat) - (q11EdgeS003G004082E2LogY ^ 2))))) + ((q11EdgeS003G004082E2LogK : Rat) * L2.hi))) = N3.frac (-1802803637346) 1099511627776 := root129_rdn_cert (-1802803637346 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (1136406283589812220014993802384404144540778464022091175495465811943712138378984907096177708207638173149400777914848708989153536005961084529745473306624000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((-1802803637334 : Int)-1) * 1136406283589812220014993802384404144540778464022091175495465811943712138378984907096177708207638173149400777914848708989153536005961084529745473306624000000000000000000000 < (-1863297603946136847571627888697387648677712723865960850131034398512608004375270466735621350377953460225394285672371176976894646584047102854688340589340518978049660597215791 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 125505092328342520263141778255367141090987010369172169016629202164280397313933035431540107339311909530202044344498167037663379071263524378811773299037662990937344058589183 rfl
  have hInt119 : (-1863297603946136847571627888697387648677712723865960850131034398512608004375270466735621350377953460225394285672371176976894646584047102854688340589340518978049660597215791 : Int) * 1099511627776 ≤ (-1802803637334 : Int) * 1136406283589812220014993802384404144540778464022091175495465811943712138378984907096177708207638173149400777914848708989153536005961084529745473306624000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1010901191261469699751852024129037003449791453652919006478836609779431741065051871664637600868326263619198733570350541951490156934697560150933700007586337009062655941410816 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS003G004082E2LogY * q11EdgeS003G004082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS003G004082E2LogY) * q11EdgeS003G004082E2LogP6) / ((1 : Rat) - (q11EdgeS003G004082E2LogY ^ 2))))) + ((q11EdgeS003G004082E2LogUp - q11EdgeS003G004082E2LogDown) / q11EdgeS003G004082E2LogDown)) + ((q11EdgeS003G004082E2LogK : Rat) * L2.lo))) = N3.frac (-1802803637334) 1099511627776 := root129_rup_cert (-1802803637334 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS003G004082E2LogPositive.lo = N3.frac (-901401818673) (549755813888) := rfl
  have hBridge122 : q11EdgeS003G004082E2LogPositive.hi = N3.frac (-901401818667) (549755813888) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (-1802803637346 : Int) * 549755813888 = (-901401818673 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS003G004082E2LogY * q11EdgeS003G004082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS003G004082E2LogY) * q11EdgeS003G004082E2LogP6) / ((1 : Rat) - (q11EdgeS003G004082E2LogY ^ 2))))) + ((q11EdgeS003G004082E2LogK : Rat) * L2.hi))) = q11EdgeS003G004082E2LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (-1802803637334 : Int) * 549755813888 = (-901401818667 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS003G004082E2LogY * q11EdgeS003G004082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS003G004082E2LogY) * q11EdgeS003G004082E2LogP6) / ((1 : Rat) - (q11EdgeS003G004082E2LogY ^ 2))))) + ((q11EdgeS003G004082E2LogUp - q11EdgeS003G004082E2LogDown) / q11EdgeS003G004082E2LogDown)) + ((q11EdgeS003G004082E2LogK : Rat) * L2.lo))) = q11EdgeS003G004082E2LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_neg (not_le_of_gt hBridge66), abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS003G004082E2LogValue : QI := ⟨((-901401818673 : Rat) / 549755813888), ((-901401818667 : Rat) / 549755813888)⟩
theorem q11EdgeS003G004082E2LogValue_exact : logI q11EdgeS003G004082E2LogArgument = q11EdgeS003G004082E2LogValue := by
  refine q11LogI082_exact q11EdgeS003G004082E2LogArgument q11EdgeS003G004082E2LogK q11EdgeS003G004082E2LogPositive q11EdgeS003G004082E2LogValue q11EdgeS003G004082E2LogK_exact q11EdgeS003G004082E2LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G004082E2LogArgument = N3.frac (308791596397926490524497149189414586670481) (1591300619533030512853638941169162025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1591300619533030512853638941169162025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1591300619533030512853638941169162024999999 rfl
  have hInt7 : (0 : Int) * 1591300619533030512853638941169162025000000 < (308791596397926490524497149189414586670481 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 308791596397926490524497149189414586670480 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G004082E2LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G004082E2LogPositive.lo = N3.frac (-901401818673) (549755813888) := rfl
  have hBridge10 : q11EdgeS003G004082E2LogPositive.hi = N3.frac (-901401818667) (549755813888) := rfl
  have hBridge11 : q11EdgeS003G004082E2LogValue.lo = N3.frac (-901401818673) (549755813888) := rfl
  have hBridge12 : q11EdgeS003G004082E2LogValue.hi = N3.frac (-901401818667) (549755813888) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (-901401818673 : Int) * 549755813888 = (-901401818673 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS003G004082E2LogPositive.lo = q11EdgeS003G004082E2LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (-901401818667 : Int) * 549755813888 = (-901401818667 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS003G004082E2LogPositive.hi = q11EdgeS003G004082E2LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G004082E2AtanMagnitude : Rat := ((483342269592151318441 : Rat) / 274174847175000000000)
def q11EdgeS003G004082E2AtanReduced : Rat := ((274174847175000000000 : Rat) / 483342269592151318441)
def q11EdgeS003G004082E2AtanRatio : Rat := ((65007424757848681559 : Rat) / 1240859386359302636882)
def q11EdgeS003G004082E2AtanDown : Rat := ((57602352207 : Rat) / 1099511627776)
def q11EdgeS003G004082E2AtanUp : Rat := ((3600147013 : Rat) / 68719476736)
def q11EdgeS003G004082E2AtanIndex : Nat := 2
theorem q11EdgeS003G004082E2AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G004082E2AtanArgument = q11EdgeS003G004082E2AtanMagnitude := by
  have hBridge1 : q11EdgeS003G004082E2AtanArgument = N3.frac (483342269592151318441) (274174847175000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (274174847175000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274174847174999999999 rfl
  have hInt5 : (0 : Int) * 274174847175000000000 ≤ (483342269592151318441 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 483342269592151318441 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G004082E2AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G004082E2AtanMagnitude = N3.frac (483342269592151318441) (274174847175000000000) := rfl
  have hInt8 : (274174847175000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (274174847175000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (483342269592151318441 : Int) * 274174847175000000000 = (483342269592151318441 : Int) * 274174847175000000000 := rfl
  have hBridge11 : q11EdgeS003G004082E2AtanArgument = q11EdgeS003G004082E2AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G004082E2AtanReduced_exact : q11AtanPArg082 q11EdgeS003G004082E2AtanMagnitude = q11EdgeS003G004082E2AtanReduced := by
  have hBridge1 : q11EdgeS003G004082E2AtanMagnitude = N3.frac (483342269592151318441) (274174847175000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (274174847175000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274174847174999999999 rfl
  have hInt5 : (1 : Int) * 274174847175000000000 < (483342269592151318441 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 209167422417151318440 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS003G004082E2AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274174847175000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (483342269592151318441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (483342269592151318441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 274174847175000000000 * (483342269592151318441 : Int) = (274174847175000000000 : Int) * 1 * (483342269592151318441 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS003G004082E2AtanMagnitude) = N3.frac (274174847175000000000) (483342269592151318441) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS003G004082E2AtanReduced = N3.frac (274174847175000000000) (483342269592151318441) := rfl
  have hInt14 : (483342269592151318441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (483342269592151318441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (274174847175000000000 : Int) * 483342269592151318441 = (274174847175000000000 : Int) * 483342269592151318441 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS003G004082E2AtanMagnitude) = q11EdgeS003G004082E2AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS003G004082E2AtanIndex_exact : atIdx q11EdgeS003G004082E2AtanReduced = q11EdgeS003G004082E2AtanIndex := by
  have hBridge1 : q11EdgeS003G004082E2AtanReduced = N3.frac (274174847175000000000) (483342269592151318441) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (483342269592151318441 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 483342269592151318440 rfl
  have hInt12 : (1 : Int) * 483342269592151318441 ≤ (274174847175000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1710056507807848681559 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS003G004082E2AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt23 : 0 < (483342269592151318441 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 483342269592151318440 rfl
  have hInt24 : (3 : Int) * 483342269592151318441 ≤ (274174847175000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 743371968623546044677 rfl
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS003G004082E2AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := rfl
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (483342269592151318441 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 483342269592151318440 rfl
  have hInt35 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt36 : (274174847175000000000 : Int) * 8 < (5 : Int) * 483342269592151318441 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 223312570560756592204 rfl
  have hBridge37 : q11EdgeS003G004082E2AtanReduced < ((5 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge33] using N3.lt hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_pos hBridge37, q11EdgeS003G004082E2AtanIndex]
theorem q11EdgeS003G004082E2AtanRatio_exact : (q11EdgeS003G004082E2AtanReduced - (q11EdgeS003G004082E2AtanIndex : Rat) / 4) / (1 + q11EdgeS003G004082E2AtanReduced * ((q11EdgeS003G004082E2AtanIndex : Rat) / 4)) = q11EdgeS003G004082E2AtanRatio := by
  have hBridge1 : q11EdgeS003G004082E2AtanReduced = N3.frac (274174847175000000000) (483342269592151318441) := rfl
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge3 : (q11EdgeS003G004082E2AtanIndex : Rat) = (2 : Rat) := by simp only [q11EdgeS003G004082E2AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS003G004082E2AtanIndex : Rat) = N3.frac (2) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2 : Int) * 1 * (2 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G004082E2AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (2) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (483342269592151318441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (966684539184302636882 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((274174847175000000000 : Int) * 2 - (1 : Int) * 483342269592151318441) * (966684539184302636882 : Int) = (65007424757848681559 : Int) * 483342269592151318441 * 2 := rfl
  have hBridge16 : (q11EdgeS003G004082E2AtanReduced - ((q11EdgeS003G004082E2AtanIndex : Rat) / (4 : Rat))) = N3.frac (65007424757848681559) (966684539184302636882) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (483342269592151318441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (483342269592151318441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (274174847175000000000 : Int) * (1 : Int) * (483342269592151318441 : Int) = (137087423587500000000 : Int) * 483342269592151318441 * 2 := rfl
  have hBridge22 : (q11EdgeS003G004082E2AtanReduced * ((q11EdgeS003G004082E2AtanIndex : Rat) / (4 : Rat))) = N3.frac (137087423587500000000) (483342269592151318441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (483342269592151318441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (483342269592151318441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 483342269592151318441 + (137087423587500000000 : Int) * 1) * (483342269592151318441 : Int) = (620429693179651318441 : Int) * 1 * 483342269592151318441 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G004082E2AtanReduced * ((q11EdgeS003G004082E2AtanIndex : Rat) / (4 : Rat)))) = N3.frac (620429693179651318441) (483342269592151318441) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (966684539184302636882 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (483342269592151318441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1240859386359302636882 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (620429693179651318441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (65007424757848681559 : Int) * 483342269592151318441 * (1240859386359302636882 : Int) = (65007424757848681559 : Int) * 966684539184302636882 * (620429693179651318441 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G004082E2AtanReduced - ((q11EdgeS003G004082E2AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G004082E2AtanReduced * ((q11EdgeS003G004082E2AtanIndex : Rat) / (4 : Rat))))) = N3.frac (65007424757848681559) (1240859386359302636882) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G004082E2AtanRatio = N3.frac (65007424757848681559) (1240859386359302636882) := rfl
  have hInt35 : (1240859386359302636882 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (1240859386359302636882 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (65007424757848681559 : Int) * 1240859386359302636882 = (65007424757848681559 : Int) * 1240859386359302636882 := rfl
  have hBridge38 : ((q11EdgeS003G004082E2AtanReduced - ((q11EdgeS003G004082E2AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G004082E2AtanReduced * ((q11EdgeS003G004082E2AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G004082E2AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G004082E2AtanDown_exact : rdn q11EdgeS003G004082E2AtanRatio = q11EdgeS003G004082E2AtanDown := by
  have hBridge1 : q11EdgeS003G004082E2AtanRatio = N3.frac (65007424757848681559) (1240859386359302636882) := rfl
  have hInt2 : 0 < (1240859386359302636882 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (57602352207 : Int) * 1240859386359302636882 ≤ (65007424757848681559 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 597604552250771084210 rfl
  have hInt4 : (65007424757848681559 : Int) * 1099511627776 < ((57602352207 : Int)+1) * 1240859386359302636882 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 643254834108531552671 rfl
  have hBridge5 : (rdn q11EdgeS003G004082E2AtanRatio) = N3.frac (57602352207) 1099511627776 := root129_rdn_cert (57602352207 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G004082E2AtanDown = N3.frac (57602352207) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (57602352207 : Int) * 1099511627776 = (57602352207 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G004082E2AtanRatio) = q11EdgeS003G004082E2AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G004082E2AtanUp_exact : rup q11EdgeS003G004082E2AtanRatio = q11EdgeS003G004082E2AtanUp := by
  have hBridge1 : q11EdgeS003G004082E2AtanRatio = N3.frac (65007424757848681559) (1240859386359302636882) := rfl
  have hInt2 : 0 < (1240859386359302636882 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((57602352208 : Int)-1) * 1240859386359302636882 < (65007424757848681559 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 597604552250771084209 rfl
  have hInt4 : (65007424757848681559 : Int) * 1099511627776 ≤ (57602352208 : Int) * 1240859386359302636882 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 643254834108531552672 rfl
  have hBridge5 : (rup q11EdgeS003G004082E2AtanRatio) = N3.frac (57602352208) 1099511627776 := root129_rup_cert (57602352208 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G004082E2AtanUp = N3.frac (3600147013) (68719476736) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (57602352208 : Int) * 68719476736 = (3600147013 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G004082E2AtanRatio) = q11EdgeS003G004082E2AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G004082E2AtanH0 : Rat := ((993258164790231077682275385387863511520146427701510716947912328124197753904416430489956471886074423420765558972660237784637 : Rat) / (385 * 2 ^ 400))
def q11EdgeS003G004082E2AtanH1 : Rat := ((821003431338486692871727874692049430044200600284039983444964115666191679782728718325426980309333481 : Rat) / (1155 * 2 ^ 320))
def q11EdgeS003G004082E2AtanH2 : Rat := ((135781080134620338235159584103814097980834058818243568585432622349701727357 : Rat) / (385 * 2 ^ 240))
def q11EdgeS003G004082E2AtanH3 : Rat := ((16042276575305489039533617717378155897876343251271 : Rat) / (77 * 2 ^ 160))
def q11EdgeS003G004082E2AtanH4 : Rat := ((13268321736942907421830295 : Rat) / (99 * 2 ^ 80))
def q11EdgeS003G004082E2AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G004082E2AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G004082E2AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G004082E2AtanP1 : Rat := ((3318030979779277770849 : Rat) / (1 * 2 ^ 80))
def q11EdgeS003G004082E2AtanP2 : Rat := ((11009329582775034011453364106481386554180801 : Rat) / (1 * 2 ^ 160))
def q11EdgeS003G004082E2AtanP3 : Rat := ((36529296622248033453587782650967431189266723271886874964593270049 : Rat) / (1 * 2 ^ 240))
def q11EdgeS003G004082E2AtanP4 : Rat := ((121205337862165504463299974260714547171624415700412460042230553830003877256732197001601 : Rat) / (1 * 2 ^ 320))
def q11EdgeS003G004082E2AtanP5 : Rat := ((402163065941279401338620316701017454263695350120552457991000164739853674818315086719696306354952948964129249 : Rat) / (1 * 2 ^ 400))
def q11EdgeS003G004082E2AtanP6 : Rat := ((1334389511716181586080635885739008261078608094087097763279925352684532294256626596021881339814639516068933534561050275823040462401 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS003G004082E2AtanH6_exact : hsum (-q11EdgeS003G004082E2AtanDown ^ 2) 6 0 = q11EdgeS003G004082E2AtanH6 := by
  have hBridge1 : q11EdgeS003G004082E2AtanDown = N3.frac (57602352207) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (57602352207 : Int) * (57602352207 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3318030979779277770849 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G004082E2AtanDown * q11EdgeS003G004082E2AtanDown) = N3.frac (3318030979779277770849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G004082E2AtanDown ^ 2) = (q11EdgeS003G004082E2AtanDown * q11EdgeS003G004082E2AtanDown) := pow_two q11EdgeS003G004082E2AtanDown
  have hBridge8 : (q11EdgeS003G004082E2AtanDown ^ 2) = N3.frac (3318030979779277770849) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G004082E2AtanDown ^ 2)) = N3.frac (-3318030979779277770849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3318030979779277770849) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G004082E2AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G004082E2AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G004082E2AtanH5_exact : hsum (-q11EdgeS003G004082E2AtanDown ^ 2) 5 1 = q11EdgeS003G004082E2AtanH5 := by
  have hBridge1 : q11EdgeS003G004082E2AtanDown = N3.frac (57602352207) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (57602352207 : Int) * (57602352207 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3318030979779277770849 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G004082E2AtanDown * q11EdgeS003G004082E2AtanDown) = N3.frac (3318030979779277770849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G004082E2AtanDown ^ 2) = (q11EdgeS003G004082E2AtanDown * q11EdgeS003G004082E2AtanDown) := pow_two q11EdgeS003G004082E2AtanDown
  have hBridge8 : (q11EdgeS003G004082E2AtanDown ^ 2) = N3.frac (3318030979779277770849) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G004082E2AtanDown ^ 2)) = N3.frac (-3318030979779277770849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3318030979779277770849) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G004082E2AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G004082E2AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-3318030979779277770849 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G004082E2AtanDown ^ 2)) * q11EdgeS003G004082E2AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G004082E2AtanDown ^ 2)) * q11EdgeS003G004082E2AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G004082E2AtanDown ^ 2)) * q11EdgeS003G004082E2AtanH6)) = q11EdgeS003G004082E2AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G004082E2AtanDown ^ 2) 5 0 q11EdgeS003G004082E2AtanH6 q11EdgeS003G004082E2AtanH5 q11EdgeS003G004082E2AtanH6_exact hBridge33
private theorem root158SharedFracBridge_b0ca5a7bac8c68b3 : q11EdgeS003G004082E2AtanH4 = N3.frac (13268321736942907421830295) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G004082E2AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G004082E2AtanH4_exact : hsum (-q11EdgeS003G004082E2AtanDown ^ 2) 4 2 = q11EdgeS003G004082E2AtanH4 := by
  have hBridge1 : q11EdgeS003G004082E2AtanDown = N3.frac (57602352207) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (57602352207 : Int) * (57602352207 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3318030979779277770849 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G004082E2AtanDown * q11EdgeS003G004082E2AtanDown) = N3.frac (3318030979779277770849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G004082E2AtanDown ^ 2) = (q11EdgeS003G004082E2AtanDown * q11EdgeS003G004082E2AtanDown) := pow_two q11EdgeS003G004082E2AtanDown
  have hBridge8 : (q11EdgeS003G004082E2AtanDown ^ 2) = N3.frac (3318030979779277770849) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G004082E2AtanDown ^ 2)) = N3.frac (-3318030979779277770849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3318030979779277770849) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G004082E2AtanH4 = N3.frac (13268321736942907421830295) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_b0ca5a7bac8c68b3
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G004082E2AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-3318030979779277770849 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-3318030979779277770849 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G004082E2AtanDown ^ 2)) * q11EdgeS003G004082E2AtanH5) = N3.frac (-3318030979779277770849) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-3318030979779277770849 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13268321736942907421830295 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G004082E2AtanDown ^ 2)) * q11EdgeS003G004082E2AtanH5)) = N3.frac (13268321736942907421830295) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13268321736942907421830295 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13268321736942907421830295 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G004082E2AtanDown ^ 2)) * q11EdgeS003G004082E2AtanH5)) = q11EdgeS003G004082E2AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G004082E2AtanDown ^ 2) 4 1 q11EdgeS003G004082E2AtanH5 q11EdgeS003G004082E2AtanH4 q11EdgeS003G004082E2AtanH5_exact hBridge33
private theorem root158SharedFracBridge_321f49842a38b0fc : q11EdgeS003G004082E2AtanH3 = N3.frac (16042276575305489039533617717378155897876343251271) (((77 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G004082E2AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G004082E2AtanH3_exact : hsum (-q11EdgeS003G004082E2AtanDown ^ 2) 3 3 = q11EdgeS003G004082E2AtanH3 := by
  have hBridge1 : q11EdgeS003G004082E2AtanDown = N3.frac (57602352207) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (57602352207 : Int) * (57602352207 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3318030979779277770849 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G004082E2AtanDown * q11EdgeS003G004082E2AtanDown) = N3.frac (3318030979779277770849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G004082E2AtanDown ^ 2) = (q11EdgeS003G004082E2AtanDown * q11EdgeS003G004082E2AtanDown) := pow_two q11EdgeS003G004082E2AtanDown
  have hBridge8 : (q11EdgeS003G004082E2AtanDown ^ 2) = N3.frac (3318030979779277770849) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G004082E2AtanDown ^ 2)) = N3.frac (-3318030979779277770849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3318030979779277770849) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G004082E2AtanH3 = N3.frac (16042276575305489039533617717378155897876343251271) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_321f49842a38b0fc
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G004082E2AtanH4 = N3.frac (13268321736942907421830295) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_b0ca5a7bac8c68b3
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-3318030979779277770849 : Int) * (13268321736942907421830295 : Int) * (((11 * 2 ^ 160 : Nat) : Int) : Int) = (-4891633619206151529559348928708188334130674495 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G004082E2AtanDown ^ 2)) * q11EdgeS003G004082E2AtanH4) = N3.frac (-4891633619206151529559348928708188334130674495) (((11 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 160 : Nat) : Int) + (-4891633619206151529559348928708188334130674495 : Int) * 7) * (((77 * 2 ^ 160 : Nat) : Int) : Int) = (16042276575305489039533617717378155897876343251271 : Int) * 7 * ((11 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G004082E2AtanDown ^ 2)) * q11EdgeS003G004082E2AtanH4)) = N3.frac (16042276575305489039533617717378155897876343251271) (((77 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (16042276575305489039533617717378155897876343251271 : Int) * ((77 * 2 ^ 160 : Nat) : Int) = (16042276575305489039533617717378155897876343251271 : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G004082E2AtanDown ^ 2)) * q11EdgeS003G004082E2AtanH4)) = q11EdgeS003G004082E2AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G004082E2AtanDown ^ 2) 3 2 q11EdgeS003G004082E2AtanH4 q11EdgeS003G004082E2AtanH3 q11EdgeS003G004082E2AtanH4_exact hBridge33
private theorem root158SharedFracBridge_982f919d25bfe2d9 : q11EdgeS003G004082E2AtanH2 = N3.frac (135781080134620338235159584103814097980834058818243568585432622349701727357) (((385 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G004082E2AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G004082E2AtanH2_exact : hsum (-q11EdgeS003G004082E2AtanDown ^ 2) 2 4 = q11EdgeS003G004082E2AtanH2 := by
  have hBridge1 : q11EdgeS003G004082E2AtanDown = N3.frac (57602352207) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (57602352207 : Int) * (57602352207 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3318030979779277770849 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G004082E2AtanDown * q11EdgeS003G004082E2AtanDown) = N3.frac (3318030979779277770849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G004082E2AtanDown ^ 2) = (q11EdgeS003G004082E2AtanDown * q11EdgeS003G004082E2AtanDown) := pow_two q11EdgeS003G004082E2AtanDown
  have hBridge8 : (q11EdgeS003G004082E2AtanDown ^ 2) = N3.frac (3318030979779277770849) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G004082E2AtanDown ^ 2)) = N3.frac (-3318030979779277770849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3318030979779277770849) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G004082E2AtanH2 = N3.frac (135781080134620338235159584103814097980834058818243568585432622349701727357) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_982f919d25bfe2d9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G004082E2AtanH3 = N3.frac (16042276575305489039533617717378155897876343251271) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_321f49842a38b0fc
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-3318030979779277770849 : Int) * (16042276575305489039533617717378155897876343251271 : Int) * (((77 * 2 ^ 240 : Nat) : Int) : Int) = (-53228770663051028550864690678125547576440248235818237986211029965999079 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G004082E2AtanDown ^ 2)) * q11EdgeS003G004082E2AtanH3) = N3.frac (-53228770663051028550864690678125547576440248235818237986211029965999079) (((77 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 240 : Nat) : Int) + (-53228770663051028550864690678125547576440248235818237986211029965999079 : Int) * 5) * (((385 * 2 ^ 240 : Nat) : Int) : Int) = (135781080134620338235159584103814097980834058818243568585432622349701727357 : Int) * 5 * ((77 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G004082E2AtanDown ^ 2)) * q11EdgeS003G004082E2AtanH3)) = N3.frac (135781080134620338235159584103814097980834058818243568585432622349701727357) (((385 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (135781080134620338235159584103814097980834058818243568585432622349701727357 : Int) * ((385 * 2 ^ 240 : Nat) : Int) = (135781080134620338235159584103814097980834058818243568585432622349701727357 : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G004082E2AtanDown ^ 2)) * q11EdgeS003G004082E2AtanH3)) = q11EdgeS003G004082E2AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G004082E2AtanDown ^ 2) 2 3 q11EdgeS003G004082E2AtanH3 q11EdgeS003G004082E2AtanH2 q11EdgeS003G004082E2AtanH3_exact hBridge33
private theorem root158SharedFracBridge_4c4affba75039607 : q11EdgeS003G004082E2AtanH1 = N3.frac (821003431338486692871727874692049430044200600284039983444964115666191679782728718325426980309333481) (((1155 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G004082E2AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G004082E2AtanH1_exact : hsum (-q11EdgeS003G004082E2AtanDown ^ 2) 1 5 = q11EdgeS003G004082E2AtanH1 := by
  have hBridge1 : q11EdgeS003G004082E2AtanDown = N3.frac (57602352207) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (57602352207 : Int) * (57602352207 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3318030979779277770849 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G004082E2AtanDown * q11EdgeS003G004082E2AtanDown) = N3.frac (3318030979779277770849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G004082E2AtanDown ^ 2) = (q11EdgeS003G004082E2AtanDown * q11EdgeS003G004082E2AtanDown) := pow_two q11EdgeS003G004082E2AtanDown
  have hBridge8 : (q11EdgeS003G004082E2AtanDown ^ 2) = N3.frac (3318030979779277770849) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G004082E2AtanDown ^ 2)) = N3.frac (-3318030979779277770849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3318030979779277770849) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G004082E2AtanH1 = N3.frac (821003431338486692871727874692049430044200600284039983444964115666191679782728718325426980309333481) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_4c4affba75039607
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G004082E2AtanH2 = N3.frac (135781080134620338235159584103814097980834058818243568585432622349701727357) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_982f919d25bfe2d9
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-3318030979779277770849 : Int) * (135781080134620338235159584103814097980834058818243568585432622349701727357 : Int) * (((385 * 2 ^ 320 : Nat) : Int) : Int) = (-450525830354562950118494061076044692613546941090444328215634448454304880939297811137807720416093 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G004082E2AtanDown ^ 2)) * q11EdgeS003G004082E2AtanH2) = N3.frac (-450525830354562950118494061076044692613546941090444328215634448454304880939297811137807720416093) (((385 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 320 : Nat) : Int) + (-450525830354562950118494061076044692613546941090444328215634448454304880939297811137807720416093 : Int) * 3) * (((1155 * 2 ^ 320 : Nat) : Int) : Int) = (821003431338486692871727874692049430044200600284039983444964115666191679782728718325426980309333481 : Int) * 3 * ((385 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G004082E2AtanDown ^ 2)) * q11EdgeS003G004082E2AtanH2)) = N3.frac (821003431338486692871727874692049430044200600284039983444964115666191679782728718325426980309333481) (((1155 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (821003431338486692871727874692049430044200600284039983444964115666191679782728718325426980309333481 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) = (821003431338486692871727874692049430044200600284039983444964115666191679782728718325426980309333481 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G004082E2AtanDown ^ 2)) * q11EdgeS003G004082E2AtanH2)) = q11EdgeS003G004082E2AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G004082E2AtanDown ^ 2) 1 4 q11EdgeS003G004082E2AtanH2 q11EdgeS003G004082E2AtanH1 q11EdgeS003G004082E2AtanH2_exact hBridge33
private theorem root158SharedFracBridge_fac193066a144d94 : q11EdgeS003G004082E2AtanH0 = N3.frac (993258164790231077682275385387863511520146427701510716947912328124197753904416430489956471886074423420765558972660237784637) (((385 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G004082E2AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G004082E2AtanH0_exact : hsum (-q11EdgeS003G004082E2AtanDown ^ 2) 0 6 = q11EdgeS003G004082E2AtanH0 := by
  have hBridge1 : q11EdgeS003G004082E2AtanDown = N3.frac (57602352207) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (57602352207 : Int) * (57602352207 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3318030979779277770849 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G004082E2AtanDown * q11EdgeS003G004082E2AtanDown) = N3.frac (3318030979779277770849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G004082E2AtanDown ^ 2) = (q11EdgeS003G004082E2AtanDown * q11EdgeS003G004082E2AtanDown) := pow_two q11EdgeS003G004082E2AtanDown
  have hBridge8 : (q11EdgeS003G004082E2AtanDown ^ 2) = N3.frac (3318030979779277770849) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G004082E2AtanDown ^ 2)) = N3.frac (-3318030979779277770849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3318030979779277770849) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G004082E2AtanH0 = N3.frac (993258164790231077682275385387863511520146427701510716947912328124197753904416430489956471886074423420765558972660237784637) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_fac193066a144d94
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G004082E2AtanH1 = N3.frac (821003431338486692871727874692049430044200600284039983444964115666191679782728718325426980309333481) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_4c4affba75039607
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-3318030979779277770849 : Int) * (821003431338486692871727874692049430044200600284039983444964115666191679782728718325426980309333481 : Int) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (-908038273228729335253495833296060096790302537740335491891524143951580572067429442456989126778641682057162236847547165123 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G004082E2AtanDown ^ 2)) * q11EdgeS003G004082E2AtanH1) = N3.frac (-908038273228729335253495833296060096790302537740335491891524143951580572067429442456989126778641682057162236847547165123) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 400 : Nat) : Int) + (-908038273228729335253495833296060096790302537740335491891524143951580572067429442456989126778641682057162236847547165123 : Int) * 1) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (993258164790231077682275385387863511520146427701510716947912328124197753904416430489956471886074423420765558972660237784637 : Int) * 1 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G004082E2AtanDown ^ 2)) * q11EdgeS003G004082E2AtanH1)) = N3.frac (993258164790231077682275385387863511520146427701510716947912328124197753904416430489956471886074423420765558972660237784637) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (993258164790231077682275385387863511520146427701510716947912328124197753904416430489956471886074423420765558972660237784637 : Int) * ((385 * 2 ^ 400 : Nat) : Int) = (993258164790231077682275385387863511520146427701510716947912328124197753904416430489956471886074423420765558972660237784637 : Int) * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G004082E2AtanDown ^ 2)) * q11EdgeS003G004082E2AtanH1)) = q11EdgeS003G004082E2AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G004082E2AtanDown ^ 2) 0 5 q11EdgeS003G004082E2AtanH1 q11EdgeS003G004082E2AtanH0 q11EdgeS003G004082E2AtanH1_exact hBridge33
theorem q11EdgeS003G004082E2AtanP0_exact : (q11EdgeS003G004082E2AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G004082E2AtanP0 := by
  have hBridge1 : q11EdgeS003G004082E2AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G004082E2AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_b9bfda74161c5399 : q11EdgeS003G004082E2AtanP1 = N3.frac (3318030979779277770849) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G004082E2AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G004082E2AtanP1_exact : (q11EdgeS003G004082E2AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G004082E2AtanP1 := by
  have hBridge1 : q11EdgeS003G004082E2AtanP1 = N3.frac (3318030979779277770849) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_b9bfda74161c5399
  have hBridge2 : q11EdgeS003G004082E2AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G004082E2AtanDown = N3.frac (57602352207) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (57602352207 : Int) * (57602352207 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3318030979779277770849 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G004082E2AtanDown * q11EdgeS003G004082E2AtanDown) = N3.frac (3318030979779277770849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G004082E2AtanDown ^ 2) = (q11EdgeS003G004082E2AtanDown * q11EdgeS003G004082E2AtanDown) := pow_two q11EdgeS003G004082E2AtanDown
  have hBridge10 : (q11EdgeS003G004082E2AtanDown ^ 2) = N3.frac (3318030979779277770849) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (3318030979779277770849 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3318030979779277770849 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G004082E2AtanP0 * (q11EdgeS003G004082E2AtanDown ^ 2)) = N3.frac (3318030979779277770849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3318030979779277770849 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (3318030979779277770849 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G004082E2AtanP0 * (q11EdgeS003G004082E2AtanDown ^ 2)) = q11EdgeS003G004082E2AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G004082E2AtanDown ^ 2) 0 q11EdgeS003G004082E2AtanP0 q11EdgeS003G004082E2AtanP1 q11EdgeS003G004082E2AtanP0_exact hBridge19
private theorem root158SharedFracBridge_2070bba60fc0f9ad : q11EdgeS003G004082E2AtanP2 = N3.frac (11009329582775034011453364106481386554180801) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G004082E2AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G004082E2AtanP2_exact : (q11EdgeS003G004082E2AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G004082E2AtanP2 := by
  have hBridge1 : q11EdgeS003G004082E2AtanP2 = N3.frac (11009329582775034011453364106481386554180801) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_2070bba60fc0f9ad
  have hBridge2 : q11EdgeS003G004082E2AtanP1 = N3.frac (3318030979779277770849) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_b9bfda74161c5399
  have hBridge3 : q11EdgeS003G004082E2AtanDown = N3.frac (57602352207) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (57602352207 : Int) * (57602352207 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3318030979779277770849 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G004082E2AtanDown * q11EdgeS003G004082E2AtanDown) = N3.frac (3318030979779277770849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G004082E2AtanDown ^ 2) = (q11EdgeS003G004082E2AtanDown * q11EdgeS003G004082E2AtanDown) := pow_two q11EdgeS003G004082E2AtanDown
  have hBridge10 : (q11EdgeS003G004082E2AtanDown ^ 2) = N3.frac (3318030979779277770849) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3318030979779277770849 : Int) * (3318030979779277770849 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (11009329582775034011453364106481386554180801 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G004082E2AtanP1 * (q11EdgeS003G004082E2AtanDown ^ 2)) = N3.frac (11009329582775034011453364106481386554180801) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (11009329582775034011453364106481386554180801 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (11009329582775034011453364106481386554180801 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G004082E2AtanP1 * (q11EdgeS003G004082E2AtanDown ^ 2)) = q11EdgeS003G004082E2AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G004082E2AtanDown ^ 2) 1 q11EdgeS003G004082E2AtanP1 q11EdgeS003G004082E2AtanP2 q11EdgeS003G004082E2AtanP1_exact hBridge19
private theorem root158SharedFracBridge_ddc984b4d6a9252a : q11EdgeS003G004082E2AtanP3 = N3.frac (36529296622248033453587782650967431189266723271886874964593270049) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G004082E2AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G004082E2AtanP3_exact : (q11EdgeS003G004082E2AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G004082E2AtanP3 := by
  have hBridge1 : q11EdgeS003G004082E2AtanP3 = N3.frac (36529296622248033453587782650967431189266723271886874964593270049) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_ddc984b4d6a9252a
  have hBridge2 : q11EdgeS003G004082E2AtanP2 = N3.frac (11009329582775034011453364106481386554180801) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_2070bba60fc0f9ad
  have hBridge3 : q11EdgeS003G004082E2AtanDown = N3.frac (57602352207) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (57602352207 : Int) * (57602352207 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3318030979779277770849 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G004082E2AtanDown * q11EdgeS003G004082E2AtanDown) = N3.frac (3318030979779277770849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G004082E2AtanDown ^ 2) = (q11EdgeS003G004082E2AtanDown * q11EdgeS003G004082E2AtanDown) := pow_two q11EdgeS003G004082E2AtanDown
  have hBridge10 : (q11EdgeS003G004082E2AtanDown ^ 2) = N3.frac (3318030979779277770849) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (11009329582775034011453364106481386554180801 : Int) * (3318030979779277770849 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (36529296622248033453587782650967431189266723271886874964593270049 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G004082E2AtanP2 * (q11EdgeS003G004082E2AtanDown ^ 2)) = N3.frac (36529296622248033453587782650967431189266723271886874964593270049) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (36529296622248033453587782650967431189266723271886874964593270049 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (36529296622248033453587782650967431189266723271886874964593270049 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G004082E2AtanP2 * (q11EdgeS003G004082E2AtanDown ^ 2)) = q11EdgeS003G004082E2AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G004082E2AtanDown ^ 2) 2 q11EdgeS003G004082E2AtanP2 q11EdgeS003G004082E2AtanP3 q11EdgeS003G004082E2AtanP2_exact hBridge19
private theorem root158SharedFracBridge_65a86fd70ba33cd0 : q11EdgeS003G004082E2AtanP4 = N3.frac (121205337862165504463299974260714547171624415700412460042230553830003877256732197001601) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G004082E2AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G004082E2AtanP4_exact : (q11EdgeS003G004082E2AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G004082E2AtanP4 := by
  have hBridge1 : q11EdgeS003G004082E2AtanP4 = N3.frac (121205337862165504463299974260714547171624415700412460042230553830003877256732197001601) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_65a86fd70ba33cd0
  have hBridge2 : q11EdgeS003G004082E2AtanP3 = N3.frac (36529296622248033453587782650967431189266723271886874964593270049) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_ddc984b4d6a9252a
  have hBridge3 : q11EdgeS003G004082E2AtanDown = N3.frac (57602352207) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (57602352207 : Int) * (57602352207 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3318030979779277770849 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G004082E2AtanDown * q11EdgeS003G004082E2AtanDown) = N3.frac (3318030979779277770849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G004082E2AtanDown ^ 2) = (q11EdgeS003G004082E2AtanDown * q11EdgeS003G004082E2AtanDown) := pow_two q11EdgeS003G004082E2AtanDown
  have hBridge10 : (q11EdgeS003G004082E2AtanDown ^ 2) = N3.frac (3318030979779277770849) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (36529296622248033453587782650967431189266723271886874964593270049 : Int) * (3318030979779277770849 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (121205337862165504463299974260714547171624415700412460042230553830003877256732197001601 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G004082E2AtanP3 * (q11EdgeS003G004082E2AtanDown ^ 2)) = N3.frac (121205337862165504463299974260714547171624415700412460042230553830003877256732197001601) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (121205337862165504463299974260714547171624415700412460042230553830003877256732197001601 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (121205337862165504463299974260714547171624415700412460042230553830003877256732197001601 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G004082E2AtanP3 * (q11EdgeS003G004082E2AtanDown ^ 2)) = q11EdgeS003G004082E2AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G004082E2AtanDown ^ 2) 3 q11EdgeS003G004082E2AtanP3 q11EdgeS003G004082E2AtanP4 q11EdgeS003G004082E2AtanP3_exact hBridge19
private theorem root158SharedFracBridge_ae9a20a41398636e : q11EdgeS003G004082E2AtanP5 = N3.frac (402163065941279401338620316701017454263695350120552457991000164739853674818315086719696306354952948964129249) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G004082E2AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G004082E2AtanP5_exact : (q11EdgeS003G004082E2AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G004082E2AtanP5 := by
  have hBridge1 : q11EdgeS003G004082E2AtanP5 = N3.frac (402163065941279401338620316701017454263695350120552457991000164739853674818315086719696306354952948964129249) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_ae9a20a41398636e
  have hBridge2 : q11EdgeS003G004082E2AtanP4 = N3.frac (121205337862165504463299974260714547171624415700412460042230553830003877256732197001601) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_65a86fd70ba33cd0
  have hBridge3 : q11EdgeS003G004082E2AtanDown = N3.frac (57602352207) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (57602352207 : Int) * (57602352207 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3318030979779277770849 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G004082E2AtanDown * q11EdgeS003G004082E2AtanDown) = N3.frac (3318030979779277770849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G004082E2AtanDown ^ 2) = (q11EdgeS003G004082E2AtanDown * q11EdgeS003G004082E2AtanDown) := pow_two q11EdgeS003G004082E2AtanDown
  have hBridge10 : (q11EdgeS003G004082E2AtanDown ^ 2) = N3.frac (3318030979779277770849) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (121205337862165504463299974260714547171624415700412460042230553830003877256732197001601 : Int) * (3318030979779277770849 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (402163065941279401338620316701017454263695350120552457991000164739853674818315086719696306354952948964129249 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G004082E2AtanP4 * (q11EdgeS003G004082E2AtanDown ^ 2)) = N3.frac (402163065941279401338620316701017454263695350120552457991000164739853674818315086719696306354952948964129249) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (402163065941279401338620316701017454263695350120552457991000164739853674818315086719696306354952948964129249 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (402163065941279401338620316701017454263695350120552457991000164739853674818315086719696306354952948964129249 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G004082E2AtanP4 * (q11EdgeS003G004082E2AtanDown ^ 2)) = q11EdgeS003G004082E2AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G004082E2AtanDown ^ 2) 4 q11EdgeS003G004082E2AtanP4 q11EdgeS003G004082E2AtanP5 q11EdgeS003G004082E2AtanP4_exact hBridge19
private theorem root158SharedFracBridge_deda698cdbb65ded : q11EdgeS003G004082E2AtanP6 = N3.frac (1334389511716181586080635885739008261078608094087097763279925352684532294256626596021881339814639516068933534561050275823040462401) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS003G004082E2AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G004082E2AtanP6_exact : (q11EdgeS003G004082E2AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G004082E2AtanP6 := by
  have hBridge1 : q11EdgeS003G004082E2AtanP6 = N3.frac (1334389511716181586080635885739008261078608094087097763279925352684532294256626596021881339814639516068933534561050275823040462401) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_deda698cdbb65ded
  have hBridge2 : q11EdgeS003G004082E2AtanP5 = N3.frac (402163065941279401338620316701017454263695350120552457991000164739853674818315086719696306354952948964129249) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_ae9a20a41398636e
  have hBridge3 : q11EdgeS003G004082E2AtanDown = N3.frac (57602352207) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (57602352207 : Int) * (57602352207 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3318030979779277770849 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G004082E2AtanDown * q11EdgeS003G004082E2AtanDown) = N3.frac (3318030979779277770849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G004082E2AtanDown ^ 2) = (q11EdgeS003G004082E2AtanDown * q11EdgeS003G004082E2AtanDown) := pow_two q11EdgeS003G004082E2AtanDown
  have hBridge10 : (q11EdgeS003G004082E2AtanDown ^ 2) = N3.frac (3318030979779277770849) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (402163065941279401338620316701017454263695350120552457991000164739853674818315086719696306354952948964129249 : Int) * (3318030979779277770849 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (1334389511716181586080635885739008261078608094087097763279925352684532294256626596021881339814639516068933534561050275823040462401 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G004082E2AtanP5 * (q11EdgeS003G004082E2AtanDown ^ 2)) = N3.frac (1334389511716181586080635885739008261078608094087097763279925352684532294256626596021881339814639516068933534561050275823040462401) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1334389511716181586080635885739008261078608094087097763279925352684532294256626596021881339814639516068933534561050275823040462401 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (1334389511716181586080635885739008261078608094087097763279925352684532294256626596021881339814639516068933534561050275823040462401 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G004082E2AtanP5 * (q11EdgeS003G004082E2AtanDown ^ 2)) = q11EdgeS003G004082E2AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G004082E2AtanDown ^ 2) 5 q11EdgeS003G004082E2AtanP5 q11EdgeS003G004082E2AtanP6 q11EdgeS003G004082E2AtanP5_exact hBridge19
def q11EdgeS003G004082E2AtanSeries : QI := ⟨((899177368330484255524573273966893555792000139489120338968088642088443124617566164854547589296637950122813684793617412394997994233181369342020571199331320483697 : Rat) / (5005 * 2 ^ 520)), ((899177368346108666204165284190686901717316221352949069492223547371512816267463357869744590849035771525300253477488820679174706848222437941116020109887311949967 : Rat) / (5005 * 2 ^ 520))⟩
def q11EdgeS003G004082E2AtanShifted : QI := ⟨((845360950409763630537934977897311650045823282985331858167371423514936812420163878446989715672243781370007055253143465907676453924274622973743661147059444407958129892310493857 : Rat) / (477313995361328125 * 2 ^ 520)), ((169072190082250738091396870426269241415434841850467744868229832553055994866175926740381540381932018444276589467541281268769928934770586396016992168329531138660469181163639059 : Rat) / (95462799072265625 * 2 ^ 520))⟩
def q11EdgeS003G004082E2AtanPositive : QI := ⟨((345624987216871415908002432415184057627441442903575067529276441373002164115706332206476369566954367144316228887966565273679609186556793501918647208973023175639195701772938989 : Rat) / (95462799072265625 * 2 ^ 520)), ((1728124936085847139467253196306214940198266148001193270698582092835576752124929352935960408897690844646552419930441341957841330609391495593635101923959405359656149162664809823 : Rat) / (477313995361328125 * 2 ^ 520))⟩
def q11EdgeS003G004082E2AtanValue : QI := ⟨((72485821797 : Rat) / 68719476736), ((579886574377 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_b5e3a322bf1c9af5 : q11EdgeS003G004082E2AtanSeries.lo = N3.frac (899177368330484255524573273966893555792000139489120338968088642088443124617566164854547589296637950122813684793617412394997994233181369342020571199331320483697) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G004082E2AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_d8445e6c36c75a1f : q11EdgeS003G004082E2AtanSeries.hi = N3.frac (899177368346108666204165284190686901717316221352949069492223547371512816267463357869744590849035771525300253477488820679174706848222437941116020109887311949967) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G004082E2AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G004082E2AtanSeries_exact : atser q11EdgeS003G004082E2AtanRatio = q11EdgeS003G004082E2AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G004082E2AtanRatio q11EdgeS003G004082E2AtanDown q11EdgeS003G004082E2AtanUp q11EdgeS003G004082E2AtanH0 q11EdgeS003G004082E2AtanP6 q11EdgeS003G004082E2AtanSeries
    q11EdgeS003G004082E2AtanDown_exact q11EdgeS003G004082E2AtanUp_exact q11EdgeS003G004082E2AtanH0_exact q11EdgeS003G004082E2AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G004082E2AtanDown = N3.frac (57602352207) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G004082E2AtanUp = N3.frac (3600147013) (68719476736) := rfl
  have hBridge6 : q11EdgeS003G004082E2AtanH0 = N3.frac (993258164790231077682275385387863511520146427701510716947912328124197753904416430489956471886074423420765558972660237784637) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_fac193066a144d94
  have hBridge7 : q11EdgeS003G004082E2AtanP6 = N3.frac (1334389511716181586080635885739008261078608094087097763279925352684532294256626596021881339814639516068933534561050275823040462401) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_deda698cdbb65ded
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (57602352207 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 57602352207 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS003G004082E2AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (57602352207 : Int) * (993258164790231077682275385387863511520146427701510716947912328124197753904416430489956471886074423420765558972660237784637 : Int) * (((385 * 2 ^ 440 : Nat) : Int) : Int) = (57214006640725336809571603990278375293827276504675281783618729997967390659720504641880206269680752516497387485518404100615029887643859 : Int) * 1099511627776 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G004082E2AtanDown * q11EdgeS003G004082E2AtanH0) = N3.frac (57214006640725336809571603990278375293827276504675281783618729997967390659720504641880206269680752516497387485518404100615029887643859) (((385 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (57602352207 : Int) * (1334389511716181586080635885739008261078608094087097763279925352684532294256626596021881339814639516068933534561050275823040462401 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (76863974635202244742584676992861762333532593148925999494892171698003122174835968427735914014763917499342745548659025131793273520834542869007 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS003G004082E2AtanDown * q11EdgeS003G004082E2AtanP6) = N3.frac (76863974635202244742584676992861762333532593148925999494892171698003122174835968427735914014763917499342745548659025131793273520834542869007) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (76863974635202244742584676992861762333532593148925999494892171698003122174835968427735914014763917499342745548659025131793273520834542869007 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (76863974635202244742584676992861762333532593148925999494892171698003122174835968427735914014763917499342745548659025131793273520834542869007 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS003G004082E2AtanDown * q11EdgeS003G004082E2AtanP6) / (13 : Rat)) = N3.frac (76863974635202244742584676992861762333532593148925999494892171698003122174835968427735914014763917499342745548659025131793273520834542869007) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : ((57214006640725336809571603990278375293827276504675281783618729997967390659720504641880206269680752516497387485518404100615029887643859 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (76863974635202244742584676992861762333532593148925999494892171698003122174835968427735914014763917499342745548659025131793273520834542869007 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (899177368330484255524573273966893555792000139489120338968088642088443124617566164854547589296637950122813684793617412394997994233181369342020571199331320483697 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS003G004082E2AtanDown * q11EdgeS003G004082E2AtanH0) - ((q11EdgeS003G004082E2AtanDown * q11EdgeS003G004082E2AtanP6) / (13 : Rat))) = N3.frac (899177368330484255524573273966893555792000139489120338968088642088443124617566164854547589296637950122813684793617412394997994233181369342020571199331320483697) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt37 : ((57214006640725336809571603990278375293827276504675281783618729997967390659720504641880206269680752516497387485518404100615029887643859 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (76863974635202244742584676992861762333532593148925999494892171698003122174835968427735914014763917499342745548659025131793273520834542869007 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (899177368330484314709833743072622007582201423992677335788185366761462735684538372316951663920333639479467476161833886888912066700630720822841182241929329619087 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS003G004082E2AtanDown * q11EdgeS003G004082E2AtanH0) + ((q11EdgeS003G004082E2AtanDown * q11EdgeS003G004082E2AtanP6) / (13 : Rat))) = N3.frac (899177368330484314709833743072622007582201423992677335788185366761462735684538372316951663920333639479467476161833886888912066700630720822841182241929329619087) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((3600147013 : Int) * 1099511627776 - (57602352207 : Int) * 68719476736) * (1099511627776 : Int) = (1 : Int) * 68719476736 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS003G004082E2AtanUp - q11EdgeS003G004082E2AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt47 : ((899177368330484314709833743072622007582201423992677335788185366761462735684538372316951663920333639479467476161833886888912066700630720822841182241929329619087 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 520 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (899177368346108666204165284190686901717316221352949069492223547371512816267463357869744590849035771525300253477488820679174706848222437941116020109887311949967 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS003G004082E2AtanDown * q11EdgeS003G004082E2AtanH0) + ((q11EdgeS003G004082E2AtanDown * q11EdgeS003G004082E2AtanP6) / (13 : Rat))) + (q11EdgeS003G004082E2AtanUp - q11EdgeS003G004082E2AtanDown)) = N3.frac (899177368346108666204165284190686901717316221352949069492223547371512816267463357869744590849035771525300253477488820679174706848222437941116020109887311949967) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS003G004082E2AtanSeries.lo = N3.frac (899177368330484255524573273966893555792000139489120338968088642088443124617566164854547589296637950122813684793617412394997994233181369342020571199331320483697) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b5e3a322bf1c9af5
  have hBridge52 : q11EdgeS003G004082E2AtanSeries.hi = N3.frac (899177368346108666204165284190686901717316221352949069492223547371512816267463357869744590849035771525300253477488820679174706848222437941116020109887311949967) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d8445e6c36c75a1f
  have hInt53 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt54 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (899177368330484255524573273966893555792000139489120338968088642088443124617566164854547589296637950122813684793617412394997994233181369342020571199331320483697 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (899177368330484255524573273966893555792000139489120338968088642088443124617566164854547589296637950122813684793617412394997994233181369342020571199331320483697 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS003G004082E2AtanDown * q11EdgeS003G004082E2AtanH0) - ((q11EdgeS003G004082E2AtanDown * q11EdgeS003G004082E2AtanP6) / (13 : Rat))) = q11EdgeS003G004082E2AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt58 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (899177368346108666204165284190686901717316221352949069492223547371512816267463357869744590849035771525300253477488820679174706848222437941116020109887311949967 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (899177368346108666204165284190686901717316221352949069492223547371512816267463357869744590849035771525300253477488820679174706848222437941116020109887311949967 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS003G004082E2AtanDown * q11EdgeS003G004082E2AtanH0) + ((q11EdgeS003G004082E2AtanDown * q11EdgeS003G004082E2AtanP6) / (13 : Rat))) + (q11EdgeS003G004082E2AtanUp - q11EdgeS003G004082E2AtanDown)) = q11EdgeS003G004082E2AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_9b10a6d4ccf284c8 : q11EdgeS003G004082E2AtanShifted.lo = N3.frac (845360950409763630537934977897311650045823282985331858167371423514936812420163878446989715672243781370007055253143465907676453924274622973743661147059444407958129892310493857) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G004082E2AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_bf8d710b7223b5c2 : q11EdgeS003G004082E2AtanShifted.hi = N3.frac (169072190082250738091396870426269241415434841850467744868229832553055994866175926740381540381932018444276589467541281268769928934770586396016992168329531138660469181163639059) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G004082E2AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G004082E2AtanShifted_exact : atanS q11EdgeS003G004082E2AtanReduced = q11EdgeS003G004082E2AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G004082E2AtanReduced q11EdgeS003G004082E2AtanRatio q11EdgeS003G004082E2AtanIndex q11EdgeS003G004082E2AtanSeries q11EdgeS003G004082E2AtanShifted
    q11EdgeS003G004082E2AtanIndex_exact q11EdgeS003G004082E2AtanRatio_exact q11EdgeS003G004082E2AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 2).lo = N3.frac (463647609000806116214) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 2).hi = N3.frac (463647609000806116215) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS003G004082E2AtanSeries.lo = N3.frac (899177368330484255524573273966893555792000139489120338968088642088443124617566164854547589296637950122813684793617412394997994233181369342020571199331320483697) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b5e3a322bf1c9af5
  have hBridge9 : q11EdgeS003G004082E2AtanSeries.hi = N3.frac (899177368346108666204165284190686901717316221352949069492223547371512816267463357869744590849035771525300253477488820679174706848222437941116020109887311949967) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d8445e6c36c75a1f
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt12 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt13 : ((463647609000806116214 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (899177368330484255524573273966893555792000139489120338968088642088443124617566164854547589296637950122813684793617412394997994233181369342020571199331320483697 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (845360950409763630537934977897311650045823282985331858167371423514936812420163878446989715672243781370007055253143465907676453924274622973743661147059444407958129892310493857 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 2).lo + q11EdgeS003G004082E2AtanSeries.lo) = N3.frac (845360950409763630537934977897311650045823282985331858167371423514936812420163878446989715672243781370007055253143465907676453924274622973743661147059444407958129892310493857) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt17 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt18 : ((463647609000806116215 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (899177368346108666204165284190686901717316221352949069492223547371512816267463357869744590849035771525300253477488820679174706848222437941116020109887311949967 : Int) * 1000000000000000000000) * (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) = (169072190082250738091396870426269241415434841850467744868229832553055994866175926740381540381932018444276589467541281268769928934770586396016992168329531138660469181163639059 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 2).hi + q11EdgeS003G004082E2AtanSeries.hi) = N3.frac (169072190082250738091396870426269241415434841850467744868229832553055994866175926740381540381932018444276589467541281268769928934770586396016992168329531138660469181163639059) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS003G004082E2AtanShifted.lo = N3.frac (845360950409763630537934977897311650045823282985331858167371423514936812420163878446989715672243781370007055253143465907676453924274622973743661147059444407958129892310493857) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9b10a6d4ccf284c8
  have hBridge21 : q11EdgeS003G004082E2AtanShifted.hi = N3.frac (169072190082250738091396870426269241415434841850467744868229832553055994866175926740381540381932018444276589467541281268769928934770586396016992168329531138660469181163639059) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_bf8d710b7223b5c2
  have hInt22 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt23 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt24 : (845360950409763630537934977897311650045823282985331858167371423514936812420163878446989715672243781370007055253143465907676453924274622973743661147059444407958129892310493857 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (845360950409763630537934977897311650045823282985331858167371423514936812420163878446989715672243781370007055253143465907676453924274622973743661147059444407958129892310493857 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 2).lo + q11EdgeS003G004082E2AtanSeries.lo) = q11EdgeS003G004082E2AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt27 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt28 : (169072190082250738091396870426269241415434841850467744868229832553055994866175926740381540381932018444276589467541281268769928934770586396016992168329531138660469181163639059 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) = (169072190082250738091396870426269241415434841850467744868229832553055994866175926740381540381932018444276589467541281268769928934770586396016992168329531138660469181163639059 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 2).hi + q11EdgeS003G004082E2AtanSeries.hi) = q11EdgeS003G004082E2AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS003G004082E2AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_3a696fb97fba6166 : q11EdgeS003G004082E2AtanPositive.lo = N3.frac (345624987216871415908002432415184057627441442903575067529276441373002164115706332206476369566954367144316228887966565273679609186556793501918647208973023175639195701772938989) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G004082E2AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_cc8a5abc023a7178 : q11EdgeS003G004082E2AtanPositive.hi = N3.frac (1728124936085847139467253196306214940198266148001193270698582092835576752124929352935960408897690844646552419930441341957841330609391495593635101923959405359656149162664809823) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G004082E2AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G004082E2AtanPositive_exact : atanP q11EdgeS003G004082E2AtanMagnitude = q11EdgeS003G004082E2AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G004082E2AtanMagnitude q11EdgeS003G004082E2AtanReduced q11EdgeS003G004082E2AtanShifted q11EdgeS003G004082E2AtanPositive
    q11EdgeS003G004082E2AtanReduced_exact q11EdgeS003G004082E2AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G004082E2AtanMagnitude = N3.frac (483342269592151318441) (274174847175000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (274174847175000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274174847174999999999 rfl
  have hInt7 : (1 : Int) * 274174847175000000000 < (483342269592151318441 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 209167422417151318440 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS003G004082E2AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS003G004082E2AtanShifted.lo = N3.frac (845360950409763630537934977897311650045823282985331858167371423514936812420163878446989715672243781370007055253143465907676453924274622973743661147059444407958129892310493857) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9b10a6d4ccf284c8
  have hBridge24 : q11EdgeS003G004082E2AtanShifted.hi = N3.frac (169072190082250738091396870426269241415434841850467744868229832553055994866175926740381540381932018444276589467541281268769928934770586396016992168329531138660469181163639059) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_bf8d710b7223b5c2
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt32 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt33 : ((157079632679489661923 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) - (169072190082250738091396870426269241415434841850467744868229832553055994866175926740381540381932018444276589467541281268769928934770586396016992168329531138660469181163639059 : Int) * 100000000000000000000) * (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) = (345624987216871415908002432415184057627441442903575067529276441373002164115706332206476369566954367144316228887966565273679609186556793501918647208973023175639195701772938989 : Int) * 100000000000000000000 * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G004082E2AtanShifted.hi) = N3.frac (345624987216871415908002432415184057627441442903575067529276441373002164115706332206476369566954367144316228887966565273679609186556793501918647208973023175639195701772938989) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt42 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt43 : ((314159265358979323847 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) - (845360950409763630537934977897311650045823282985331858167371423514936812420163878446989715672243781370007055253143465907676453924274622973743661147059444407958129892310493857 : Int) * 200000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (1728124936085847139467253196306214940198266148001193270698582092835576752124929352935960408897690844646552419930441341957841330609391495593635101923959405359656149162664809823 : Int) * 200000000000000000000 * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G004082E2AtanShifted.lo) = N3.frac (1728124936085847139467253196306214940198266148001193270698582092835576752124929352935960408897690844646552419930441341957841330609391495593635101923959405359656149162664809823) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS003G004082E2AtanPositive.lo = N3.frac (345624987216871415908002432415184057627441442903575067529276441373002164115706332206476369566954367144316228887966565273679609186556793501918647208973023175639195701772938989) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3a696fb97fba6166
  have hBridge46 : q11EdgeS003G004082E2AtanPositive.hi = N3.frac (1728124936085847139467253196306214940198266148001193270698582092835576752124929352935960408897690844646552419930441341957841330609391495593635101923959405359656149162664809823) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_cc8a5abc023a7178
  have hInt47 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt48 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt49 : (345624987216871415908002432415184057627441442903575067529276441373002164115706332206476369566954367144316228887966565273679609186556793501918647208973023175639195701772938989 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) = (345624987216871415908002432415184057627441442903575067529276441373002164115706332206476369566954367144316228887966565273679609186556793501918647208973023175639195701772938989 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G004082E2AtanShifted.hi) = q11EdgeS003G004082E2AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt52 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt53 : (1728124936085847139467253196306214940198266148001193270698582092835576752124929352935960408897690844646552419930441341957841330609391495593635101923959405359656149162664809823 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (1728124936085847139467253196306214940198266148001193270698582092835576752124929352935960408897690844646552419930441341957841330609391495593635101923959405359656149162664809823 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G004082E2AtanShifted.lo) = q11EdgeS003G004082E2AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS003G004082E2AtanValue_exact : atanI q11EdgeS003G004082E2AtanArgument = q11EdgeS003G004082E2AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G004082E2AtanArgument q11EdgeS003G004082E2AtanMagnitude q11EdgeS003G004082E2AtanPositive q11EdgeS003G004082E2AtanValue
    q11EdgeS003G004082E2AtanMagnitude_exact q11EdgeS003G004082E2AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G004082E2AtanArgument = N3.frac (483342269592151318441) (274174847175000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (274174847175000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274174847174999999999 rfl
  have hInt7 : (0 : Int) * 274174847175000000000 ≤ (483342269592151318441 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 483342269592151318441 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G004082E2AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G004082E2AtanPositive.lo = N3.frac (345624987216871415908002432415184057627441442903575067529276441373002164115706332206476369566954367144316228887966565273679609186556793501918647208973023175639195701772938989) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3a696fb97fba6166
  have hBridge10 : q11EdgeS003G004082E2AtanPositive.hi = N3.frac (1728124936085847139467253196306214940198266148001193270698582092835576752124929352935960408897690844646552419930441341957841330609391495593635101923959405359656149162664809823) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_cc8a5abc023a7178
  have hInt11 : 0 < ((95462799072265625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt12 : (1159773148752 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) ≤ (345624987216871415908002432415184057627441442903575067529276441373002164115706332206476369566954367144316228887966565273679609186556793501918647208973023175639195701772938989 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 146804172245635033057473960908382764868340898476840198059793500608281088922149134234254504562595800483099288630622361099027064280355584812293332070663740123786796942925758464 rfl
  have hInt13 : (345624987216871415908002432415184057627441442903575067529276441373002164115706332206476369566954367144316228887966565273679609186556793501918647208973023175639195701772938989 : Int) * 1099511627776 < ((1159773148752 : Int)+1) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 180862227604768768130846327744059910268544970332070587367483965338141904097958788709560831679227205647704468450546402008995583099887543032344853541032797476213203057074241535 rfl
  have hBridge14 : (rdn q11EdgeS003G004082E2AtanPositive.lo) = N3.frac (1159773148752) 1099511627776 := root129_rdn_cert (1159773148752 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((477313995361328125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt16 : ((1159773148754 : Int)-1) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) < (1728124936085847139467253196306214940198266148001193270698582092835576752124929352935960408897690844646552419930441341957841330609391495593635101923959405359656149162664809823 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 734027078060733830598776501042161745166685459895735664381113191818805573463205770238088098751702940483379634263126046363923037681068766893511168641263221489444454360204443647 rfl
  have hInt17 : (1728124936085847139467253196306214940198266148001193270698582092835576752124929352935960408897690844646552419930441341957841330609391495593635101923959405359656149162664809823 : Int) * 1099511627776 ≤ (1159773148754 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 904304921191285175342824942220051630517743884148818262755274137913309391637333844480988582457412090170639151142717769176190199220146872329679759417219466510555545639795556352 rfl
  have hBridge18 : (rup q11EdgeS003G004082E2AtanPositive.hi) = N3.frac (1159773148754) 1099511627776 := root129_rup_cert (1159773148754 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G004082E2AtanValue.lo = N3.frac (72485821797) (68719476736) := rfl
  have hBridge20 : q11EdgeS003G004082E2AtanValue.hi = N3.frac (579886574377) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1159773148752 : Int) * 68719476736 = (72485821797 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G004082E2AtanPositive.lo) = q11EdgeS003G004082E2AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1159773148754 : Int) * 549755813888 = (579886574377 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G004082E2AtanPositive.hi) = q11EdgeS003G004082E2AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G004082E2 : EV := ⟨⟨((-128648844699 : Rat) / 274877906944), ((-64324422349 : Rat) / 137438953472)⟩, ⟨((-901401818673 : Rat) / 1099511627776), ((-901401818667 : Rat) / 1099511627776)⟩, ⟨((72485821797 : Rat) / 68719476736), ((579886574377 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS003G004082E2AtU_exact : edge q11EdgeS003G004082E2U q11EdgeS003G004082Y = q11EdgeS003G004082E2 := by
  refine q11Edge082_exact q11EdgeS003G004082E2U q11EdgeS003G004082Y q11EdgeS003G004082E2LogArgument q11EdgeS003G004082E2AtanArgument q11EdgeS003G004082E2LogValue q11EdgeS003G004082E2AtanValue q11EdgeS003G004082E2
    q11EdgeS003G004082E2LogArgument_exact q11EdgeS003G004082E2AtanArgument_exact q11EdgeS003G004082E2LogValue_exact q11EdgeS003G004082E2AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G004082E2U = N3.frac (483342269592151318441) (1261467645059924045000) := rfl
  have hBridge5 : q11EdgeS003G004082Y = N3.frac (54834969435000000) (252293529011984809) := rfl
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
  have hInt17 : 0 < (1261467645059924045000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1261467645059924044999 rfl
  have hInt18 : (0 : Int) * 1261467645059924045000 ≤ (483342269592151318441 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 483342269592151318441 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G004082E2U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (252293529011984809 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 252293529011984808 rfl
  have hInt22 : (0 : Int) * 252293529011984809 ≤ (54834969435000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 54834969435000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G004082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G004082E2LogValue.lo = N3.frac (-901401818673) (549755813888) := rfl
  have hBridge25 : q11EdgeS003G004082E2LogValue.hi = N3.frac (-901401818667) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (-901401818673 : Int) * (1099511627776 : Int) = (-901401818673 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G004082E2LogValue.lo) = N3.frac (-901401818673) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (-901401818667 : Int) * (1099511627776 : Int) = (-901401818667 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G004082E2LogValue.hi) = N3.frac (-901401818667) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G004082E2AtanValue.lo = N3.frac (72485821797) (68719476736) := rfl
  have hBridge37 : q11EdgeS003G004082E2AtanValue.hi = N3.frac (579886574377) (549755813888) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((-901401818673 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-2000913446449 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G004082E2LogValue.lo) - (1 : Rat)) = N3.frac (-2000913446449) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1261467645059924045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (1386998343806594491780872273920000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (483342269592151318441 : Int) * (-2000913446449 : Int) * (1386998343806594491780872273920000 : Int) = (-967126046464113188182100599666009 : Int) * 1261467645059924045000 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS003G004082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G004082E2LogValue.lo) - (1 : Rat))) = N3.frac (-967126046464113188182100599666009) (1386998343806594491780872273920000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (252293529011984809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (270898114024725486675951616 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (54834969435000000 : Int) * (72485821797 : Int) * (270898114024725486675951616 : Int) = (62105590979833621479609375 : Int) * 252293529011984809 * 68719476736 := rfl
  have hBridge52 : (q11EdgeS003G004082Y * q11EdgeS003G004082E2AtanValue.lo) = N3.frac (62105590979833621479609375) (270898114024725486675951616) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (1386998343806594491780872273920000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (270898114024725486675951616 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (1386998343806594491780872273920000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-967126046464113188182100599666009 : Int) * 270898114024725486675951616 + (62105590979833621479609375 : Int) * 1386998343806594491780872273920000) * (1386998343806594491780872273920000 : Int) = (-649145420647365046206500599666009 : Int) * 1386998343806594491780872273920000 * 270898114024725486675951616 := rfl
  have hBridge57 : ((q11EdgeS003G004082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G004082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS003G004082Y * q11EdgeS003G004082E2AtanValue.lo)) = N3.frac (-649145420647365046206500599666009) (1386998343806594491780872273920000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((-901401818667 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-2000913446443 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G004082E2LogValue.hi) - (1 : Rat)) = N3.frac (-2000913446443) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (1261467645059924045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (1386998343806594491780872273920000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (483342269592151318441 : Int) * (-2000913446443 : Int) * (1386998343806594491780872273920000 : Int) = (-967126046461213134564547691755363 : Int) * 1261467645059924045000 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS003G004082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G004082E2LogValue.hi) - (1 : Rat))) = N3.frac (-967126046461213134564547691755363) (1386998343806594491780872273920000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (252293529011984809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (2167184912197803893407612928 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (54834969435000000 : Int) * (579886574377 : Int) * (2167184912197803893407612928 : Int) = (496844727839525768234296875 : Int) * 252293529011984809 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS003G004082Y * q11EdgeS003G004082E2AtanValue.hi) = N3.frac (496844727839525768234296875) (2167184912197803893407612928) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (1386998343806594491780872273920000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (2167184912197803893407612928 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1386998343806594491780872273920000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-967126046461213134564547691755363 : Int) * 2167184912197803893407612928 + (496844727839525768234296875 : Int) * 1386998343806594491780872273920000) * (1386998343806594491780872273920000 : Int) = (-649145420643916642894597691755363 : Int) * 1386998343806594491780872273920000 * 2167184912197803893407612928 := rfl
  have hBridge77 : ((q11EdgeS003G004082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G004082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS003G004082Y * q11EdgeS003G004082E2AtanValue.hi)) = N3.frac (-649145420643916642894597691755363) (1386998343806594491780872273920000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (1386998343806594491780872273920000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-514595378796 : Int) * 1386998343806594491780872273920000 ≤ (-649145420647365046206500599666009 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1258551420950148253662594272854016 rfl
  have hInt80 : (-649145420647365046206500599666009 : Int) * 1099511627776 < ((-514595378796 : Int)+1) * 1386998343806594491780872273920000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 128446922856446238118278001065983 rfl
  have hBridge81 : (rdn ((q11EdgeS003G004082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G004082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS003G004082Y * q11EdgeS003G004082E2AtanValue.lo))) = N3.frac (-514595378796) 1099511627776 := root129_rdn_cert (-514595378796 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (1386998343806594491780872273920000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-514595378792 : Int)-1) * 1386998343806594491780872273920000 < (-649145420643916642894597691755363 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 889115928228880491222188070797311 rfl
  have hInt84 : (-649145420643916642894597691755363 : Int) * 1099511627776 ≤ (-514595378792 : Int) * 1386998343806594491780872273920000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 497882415577714000558684203122688 rfl
  have hBridge85 : (rup ((q11EdgeS003G004082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G004082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS003G004082Y * q11EdgeS003G004082E2AtanValue.hi))) = N3.frac (-514595378792) 1099511627776 := root129_rup_cert (-514595378792 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G004082E2.g.lo = N3.frac (-128648844699) (274877906944) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-514595378796 : Int) * 274877906944 = (-128648844699 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G004082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G004082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS003G004082Y * q11EdgeS003G004082E2AtanValue.lo))) = q11EdgeS003G004082E2.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G004082E2.g.hi = N3.frac (-64324422349) (137438953472) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-514595378792 : Int) * 137438953472 = (-64324422349 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G004082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G004082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS003G004082Y * q11EdgeS003G004082E2AtanValue.hi))) = q11EdgeS003G004082E2.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G004082E2.l.lo = N3.frac (-901401818673) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (-901401818673 : Int) * 1099511627776 = (-901401818673 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G004082E2LogValue.lo) = q11EdgeS003G004082E2.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G004082E2.l.hi = N3.frac (-901401818667) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (-901401818667 : Int) * 1099511627776 = (-901401818667 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G004082E2LogValue.hi) = q11EdgeS003G004082E2.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G004082E2.a.lo = N3.frac (72485821797) (68719476736) := rfl
  have hInt107 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (72485821797 : Int) * 68719476736 = (72485821797 : Int) * 68719476736 := rfl
  have hBridge110 : q11EdgeS003G004082E2AtanValue.lo = q11EdgeS003G004082E2.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G004082E2.a.hi = N3.frac (579886574377) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (579886574377 : Int) * 549755813888 = (579886574377 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS003G004082E2AtanValue.hi = q11EdgeS003G004082E2.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G004082E2_exact : edge (q11EdgeS003G004082X - 2) q11EdgeS003G004082Y = q11EdgeS003G004082E2 := by
  rw [q11EdgeS003G004082E2U_exact]
  exact q11EdgeS003G004082E2AtU_exact

end Li2Lean.P0.Q11Data
end
