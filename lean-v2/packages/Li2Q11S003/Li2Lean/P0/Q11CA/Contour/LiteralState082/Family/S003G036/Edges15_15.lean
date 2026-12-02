/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S003G036.Coordinates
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
def q11EdgeS003G036082E2U : Rat := ((23034160034158003649 : Rat) / 82178501983928005000)
def q11EdgeS003G036082E2LogArgument : Rat := ((2191273290503955829806631393285097315201 : Rat) / 6753306188322459053755329023280025000000)
def q11EdgeS003G036082E2AtanArgument : Rat := ((23034160034158003649 : Rat) / 40751696431250000000)
theorem q11EdgeS003G036082E2U_exact : q11EdgeS003G036082X - 2 = q11EdgeS003G036082E2U := by
  have hBridge1 : q11EdgeS003G036082X = N3.frac (187391164002014013649) (82178501983928005000) := rfl
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt3 : (82178501983928005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (82178501983928005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((187391164002014013649 : Int) * 1 - (2 : Int) * 82178501983928005000) * (82178501983928005000 : Int) = (23034160034158003649 : Int) * 82178501983928005000 * 1 := rfl
  have hBridge7 : (q11EdgeS003G036082X - (2 : Rat)) = N3.frac (23034160034158003649) (82178501983928005000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS003G036082E2U = N3.frac (23034160034158003649) (82178501983928005000) := rfl
  have hInt9 : (82178501983928005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (82178501983928005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (23034160034158003649 : Int) * 82178501983928005000 = (23034160034158003649 : Int) * 82178501983928005000 := rfl
  have hBridge12 : (q11EdgeS003G036082X - (2 : Rat)) = q11EdgeS003G036082E2U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS003G036082E2LogArgument_exact : q11EdgeS003G036082E2U ^ 2 + q11EdgeS003G036082Y ^ 2 = q11EdgeS003G036082E2LogArgument := by
  have hBridge1 : q11EdgeS003G036082E2U = N3.frac (23034160034158003649) (82178501983928005000) := rfl
  have hInt2 : (82178501983928005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (82178501983928005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6753306188322459053755329023280025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (23034160034158003649 : Int) * (23034160034158003649 : Int) * (6753306188322459053755329023280025000000 : Int) = (530572528479201843830068893285097315201 : Int) * 82178501983928005000 * 82178501983928005000 := rfl
  have hBridge6 : (q11EdgeS003G036082E2U * q11EdgeS003G036082E2U) = N3.frac (530572528479201843830068893285097315201) (6753306188322459053755329023280025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G036082E2U ^ 2) = (q11EdgeS003G036082E2U * q11EdgeS003G036082E2U) := pow_two q11EdgeS003G036082E2U
  have hBridge8 : (q11EdgeS003G036082E2U ^ 2) = N3.frac (530572528479201843830068893285097315201) (6753306188322459053755329023280025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G036082Y = N3.frac (8150339286250000) (16435700396785601) := rfl
  have hInt10 : (16435700396785601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (16435700396785601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (270132247532898362150213160931201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8150339286250000 : Int) * (8150339286250000 : Int) * (270132247532898362150213160931201 : Int) = (66428030480990159439062500000000 : Int) * 16435700396785601 * 16435700396785601 := rfl
  have hBridge14 : (q11EdgeS003G036082Y * q11EdgeS003G036082Y) = N3.frac (66428030480990159439062500000000) (270132247532898362150213160931201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS003G036082Y ^ 2) = (q11EdgeS003G036082Y * q11EdgeS003G036082Y) := pow_two q11EdgeS003G036082Y
  have hBridge16 : (q11EdgeS003G036082Y ^ 2) = N3.frac (66428030480990159439062500000000) (270132247532898362150213160931201) := hBridge15.trans hBridge14
  have hInt17 : (6753306188322459053755329023280025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (270132247532898362150213160931201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (6753306188322459053755329023280025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((530572528479201843830068893285097315201 : Int) * 270132247532898362150213160931201 + (66428030480990159439062500000000 : Int) * 6753306188322459053755329023280025000000) * (6753306188322459053755329023280025000000 : Int) = (2191273290503955829806631393285097315201 : Int) * 6753306188322459053755329023280025000000 * 270132247532898362150213160931201 := rfl
  have hBridge21 : ((q11EdgeS003G036082E2U ^ 2) + (q11EdgeS003G036082Y ^ 2)) = N3.frac (2191273290503955829806631393285097315201) (6753306188322459053755329023280025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G036082E2LogArgument = N3.frac (2191273290503955829806631393285097315201) (6753306188322459053755329023280025000000) := rfl
  have hInt23 : (6753306188322459053755329023280025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (6753306188322459053755329023280025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2191273290503955829806631393285097315201 : Int) * 6753306188322459053755329023280025000000 = (2191273290503955829806631393285097315201 : Int) * 6753306188322459053755329023280025000000 := rfl
  have hBridge26 : ((q11EdgeS003G036082E2U ^ 2) + (q11EdgeS003G036082Y ^ 2)) = q11EdgeS003G036082E2LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G036082E2AtanArgument_exact : q11EdgeS003G036082E2U / q11EdgeS003G036082Y = q11EdgeS003G036082E2AtanArgument := by
  have hBridge1 : q11EdgeS003G036082E2U = N3.frac (23034160034158003649) (82178501983928005000) := rfl
  have hBridge2 : q11EdgeS003G036082Y = N3.frac (8150339286250000) (16435700396785601) := rfl
  have hInt3 : (82178501983928005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (16435700396785601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (40751696431250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8150339286250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (23034160034158003649 : Int) * 16435700396785601 * (40751696431250000000 : Int) = (23034160034158003649 : Int) * 82178501983928005000 * (8150339286250000 : Int) := rfl
  have hBridge8 : (q11EdgeS003G036082E2U / q11EdgeS003G036082Y) = N3.frac (23034160034158003649) (40751696431250000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G036082E2AtanArgument = N3.frac (23034160034158003649) (40751696431250000000) := rfl
  have hInt10 : (40751696431250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (40751696431250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (23034160034158003649 : Int) * 40751696431250000000 = (23034160034158003649 : Int) * 40751696431250000000 := rfl
  have hBridge13 : (q11EdgeS003G036082E2U / q11EdgeS003G036082Y) = q11EdgeS003G036082E2AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G036082E2LogK : Int := -2
def q11EdgeS003G036082E2LogDown : Rat := ((178381550855 : Rat) / 137438953472)
def q11EdgeS003G036082E2LogUp : Rat := ((1427052406841 : Rat) / 1099511627776)
def q11EdgeS003G036082E2LogY : Rat := ((40942597383 : Rat) / 315820504327)
theorem q11EdgeS003G036082E2LogK_exact : logRed q11EdgeS003G036082E2LogArgument = q11EdgeS003G036082E2LogK := by
  have hBridge1 : q11EdgeS003G036082E2LogArgument = N3.frac (2191273290503955829806631393285097315201) (6753306188322459053755329023280025000000) := rfl
  have hInt2 : (6753306188322459053755329023280025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (2094201054097211755627085899895645724801 : Int) * 2191273290503955829806631393285097315201 + (-679514108618901929920976961006078778352 : Int) * 6753306188322459053755329023280025000000 = 1 := rfl
  have hBridge4 : q11EdgeS003G036082E2LogArgument.num = (2191273290503955829806631393285097315201 : Int) ∧ q11EdgeS003G036082E2LogArgument.den = (6753306188322459053755329023280025000000 : Nat) := N3.canonical hInt2 (2094201054097211755627085899895645724801) (-679514108618901929920976961006078778352) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 130 ≤ 2191273290503955829806631393285097315201 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (2191273290503955829806631393285097315201 : Nat) < 2 ^ (130 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 2191273290503955829806631393285097315201 = 130 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 132 ≤ 6753306188322459053755329023280025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (6753306188322459053755329023280025000000 : Nat) < 2 ^ (132 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 6753306188322459053755329023280025000000 = 132 := N3.log2 hInt8 hInt9
  have hInt11 : (-2 : Int) < 0 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1 rfl
  have hInt12 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge13 : ((2 : Rat) ^ 2) = 4 := by exact_mod_cast hInt12
  have hBridge14 : ((1 : Rat) / 4) = N3.frac (1) (4) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge15 : pow2z (-2 : Int) = ((1 : Rat) / 4) := by rw [root129_pow2z_neg _ hInt11]; change 1 / (2 : Rat) ^ 2 = ((1 : Rat) / 4); rw [hBridge13]
  have hBridge16 : pow2z (-2 : Int) = ((1 : Rat) / 4) := hBridge15
  have hBridge17 : pow2z (-2 : Int) = N3.frac (1) (4) := hBridge16.trans hBridge14
  have hInt18 : (6753306188322459053755329023280025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1688326547080614763438832255820006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2191273290503955829806631393285097315201 : Int) * 4 * (1688326547080614763438832255820006250000 : Int) = (2191273290503955829806631393285097315201 : Int) * 6753306188322459053755329023280025000000 * (1 : Int) := rfl
  have hBridge23 : (q11EdgeS003G036082E2LogArgument / pow2z (-2 : Int)) = N3.frac (2191273290503955829806631393285097315201) (1688326547080614763438832255820006250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge17).trans (N3.div hInt18 hInt21 hInt19 hInt20 hInt22)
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
  have hInt40 : 0 < (1688326547080614763438832255820006250000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1688326547080614763438832255820006249999 rfl
  have hInt41 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt42 : (2191273290503955829806631393285097315201 : Int) * 3 ≤ (4 : Int) * 1688326547080614763438832255820006250000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 179486316810591564335434843424733054397 rfl
  have hBridge43 : (q11EdgeS003G036082E2LogArgument / pow2z (-2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge23, hBridge31] using N3.le hInt40 hInt41 hInt42
  have hInt44 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt45 : 0 < (1688326547080614763438832255820006250000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1688326547080614763438832255820006249999 rfl
  have hInt46 : (2 : Int) * 1688326547080614763438832255820006250000 ≤ (2191273290503955829806631393285097315201 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3197166777350637962542229668215279445603 rfl
  have hBridge47 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS003G036082E2LogArgument / pow2z (-2 : Int)) := by simpa only [hBridge39, hBridge23] using N3.le hInt44 hInt45 hInt46
  have hInt48 : (130 : Int) - 132 = -2 := rfl
  have he : (Nat.log2 q11EdgeS003G036082E2LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G036082E2LogArgument.den : Int) = -2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 2191273290503955829806631393285097315201 : Int) - (Nat.log2 6753306188322459053755329023280025000000 : Int)) = -2
    rw [hBridge7, hBridge10]
    exact hInt48
  exact root129_logRed_middle q11EdgeS003G036082E2LogArgument (-2) he hBridge43 hBridge47
theorem q11EdgeS003G036082E2LogDown_exact : rdn (q11EdgeS003G036082E2LogArgument / pow2z q11EdgeS003G036082E2LogK) = q11EdgeS003G036082E2LogDown := by
  have hInt1 : (-2 : Int) < 0 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1 rfl
  have hInt2 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge3 : ((2 : Rat) ^ 2) = 4 := by exact_mod_cast hInt2
  have hBridge4 : ((1 : Rat) / 4) = N3.frac (1) (4) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : pow2z (-2 : Int) = ((1 : Rat) / 4) := by rw [root129_pow2z_neg _ hInt1]; change 1 / (2 : Rat) ^ 2 = ((1 : Rat) / 4); rw [hBridge3]
  have hBridge6 : pow2z (-2 : Int) = ((1 : Rat) / 4) := hBridge5
  have hBridge7 : pow2z (-2 : Int) = N3.frac (1) (4) := hBridge6.trans hBridge4
  have hBridge8 : pow2z q11EdgeS003G036082E2LogK = pow2z (-2 : Int) := by simp only [q11EdgeS003G036082E2LogK]
  have hBridge9 : pow2z q11EdgeS003G036082E2LogK = N3.frac (1) (4) := hBridge8.trans hBridge7
  have hBridge10 : q11EdgeS003G036082E2LogArgument = N3.frac (2191273290503955829806631393285097315201) (6753306188322459053755329023280025000000) := rfl
  have hInt11 : (6753306188322459053755329023280025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1688326547080614763438832255820006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (2191273290503955829806631393285097315201 : Int) * 4 * (1688326547080614763438832255820006250000 : Int) = (2191273290503955829806631393285097315201 : Int) * 6753306188322459053755329023280025000000 * (1 : Int) := rfl
  have hBridge16 : (q11EdgeS003G036082E2LogArgument / pow2z q11EdgeS003G036082E2LogK) = N3.frac (2191273290503955829806631393285097315201) (1688326547080614763438832255820006250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge9).trans (N3.div hInt11 hInt14 hInt12 hInt13 hInt15)
  have hInt17 : 0 < (1688326547080614763438832255820006250000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt18 : (1427052406840 : Int) * 1688326547080614763438832255820006250000 ≤ (2191273290503955829806631393285097315201 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 818324125671296763153668192876108622976 rfl
  have hInt19 : (2191273290503955829806631393285097315201 : Int) * 1099511627776 < ((1427052406840 : Int)+1) * 1688326547080614763438832255820006250000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 870002421409318000285164062943897627023 rfl
  have hBridge20 : (rdn (q11EdgeS003G036082E2LogArgument / pow2z q11EdgeS003G036082E2LogK)) = N3.frac (1427052406840) 1099511627776 := root129_rdn_cert (1427052406840 : Int) hInt17 hBridge16 hInt18 hInt19
  have hBridge21 : q11EdgeS003G036082E2LogDown = N3.frac (178381550855) (137438953472) := rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1427052406840 : Int) * 137438953472 = (178381550855 : Int) * 1099511627776 := rfl
  have hBridge25 : (rdn (q11EdgeS003G036082E2LogArgument / pow2z q11EdgeS003G036082E2LogK)) = q11EdgeS003G036082E2LogDown := by simpa only [hBridge20, hBridge21] using N3.eq hInt22 hInt23 hInt24
  exact hBridge25
theorem q11EdgeS003G036082E2LogUp_exact : rup (q11EdgeS003G036082E2LogArgument / pow2z q11EdgeS003G036082E2LogK) = q11EdgeS003G036082E2LogUp := by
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
  have hBridge15 : pow2z q11EdgeS003G036082E2LogK = pow2z (-2 : Int) := by simp only [q11EdgeS003G036082E2LogK]
  have hBridge16 : pow2z q11EdgeS003G036082E2LogK = N3.frac (1) (4) := hBridge15.trans hBridge14
  have hBridge17 : q11EdgeS003G036082E2LogArgument = N3.frac (2191273290503955829806631393285097315201) (6753306188322459053755329023280025000000) := rfl
  have hInt18 : (6753306188322459053755329023280025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1688326547080614763438832255820006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2191273290503955829806631393285097315201 : Int) * 4 * (1688326547080614763438832255820006250000 : Int) = (2191273290503955829806631393285097315201 : Int) * 6753306188322459053755329023280025000000 * (1 : Int) := rfl
  have hBridge23 : (q11EdgeS003G036082E2LogArgument / pow2z q11EdgeS003G036082E2LogK) = N3.frac (2191273290503955829806631393285097315201) (1688326547080614763438832255820006250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge17 hBridge16).trans (N3.div hInt18 hInt21 hInt19 hInt20 hInt22)
  have hInt24 : 0 < (1688326547080614763438832255820006250000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt25 : ((1427052406841 : Int)-1) * 1688326547080614763438832255820006250000 < (2191273290503955829806631393285097315201 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 818324125671296763153668192876108622975 rfl
  have hInt26 : (2191273290503955829806631393285097315201 : Int) * 1099511627776 ≤ (1427052406841 : Int) * 1688326547080614763438832255820006250000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 870002421409318000285164062943897627024 rfl
  have hBridge27 : (rup (q11EdgeS003G036082E2LogArgument / pow2z q11EdgeS003G036082E2LogK)) = N3.frac (1427052406841) 1099511627776 := root129_rup_cert (1427052406841 : Int) hInt24 hBridge23 hInt25 hInt26
  have hBridge28 : q11EdgeS003G036082E2LogUp = N3.frac (1427052406841) (1099511627776) := rfl
  have hInt29 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1427052406841 : Int) * 1099511627776 = (1427052406841 : Int) * 1099511627776 := rfl
  have hBridge32 : (rup (q11EdgeS003G036082E2LogArgument / pow2z q11EdgeS003G036082E2LogK)) = q11EdgeS003G036082E2LogUp := by simpa only [hBridge27, hBridge28] using N3.eq hInt29 hInt30 hInt31
  exact hBridge32
theorem q11EdgeS003G036082E2LogY_exact : logCoordinate q11EdgeS003G036082E2LogDown = q11EdgeS003G036082E2LogY := by
  have hBridge1 : q11EdgeS003G036082E2LogDown = N3.frac (178381550855) (137438953472) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((178381550855 : Int) * 1 - (1 : Int) * 137438953472) * (137438953472 : Int) = (40942597383 : Int) * 137438953472 * 1 := rfl
  have hBridge7 : (q11EdgeS003G036082E2LogDown - (1 : Rat)) = N3.frac (40942597383) (137438953472) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((178381550855 : Int) * 1 + (1 : Int) * 137438953472) * (137438953472 : Int) = (315820504327 : Int) * 137438953472 * 1 := rfl
  have hBridge13 : (q11EdgeS003G036082E2LogDown + (1 : Rat)) = N3.frac (315820504327) (137438953472) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (315820504327 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (315820504327 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (40942597383 : Int) * 137438953472 * (315820504327 : Int) = (40942597383 : Int) * 137438953472 * (315820504327 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G036082E2LogDown - (1 : Rat)) / (q11EdgeS003G036082E2LogDown + (1 : Rat))) = N3.frac (40942597383) (315820504327) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G036082E2LogDown = ((q11EdgeS003G036082E2LogDown - (1 : Rat)) / (q11EdgeS003G036082E2LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G036082E2LogDown = N3.frac (40942597383) (315820504327) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G036082E2LogY = N3.frac (40942597383) (315820504327) := rfl
  have hInt23 : (315820504327 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (315820504327 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (40942597383 : Int) * 315820504327 = (40942597383 : Int) * 315820504327 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G036082E2LogDown = q11EdgeS003G036082E2LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G036082E2LogH0 : Rat := ((3822212336617601155583617041830402313767611262862640543214624841631741353139480631717540892175143497865128769801956428 : Rat) / 3800703201475916222157224769994342028622252677684358412962254349945006117867720385702473947314365788276624192670474865)
def q11EdgeS003G036082E2LogH1 : Rat := ((38494033648454856047529596421655448898535133911619579046499323006454057033438969480844539164001 : Rat) / 114315354107447893070121291097171482015563295027052237592864719073779487440653279639301823631555)
def q11EdgeS003G036082E2LogH2 : Rat := ((77336291356695375179373990578867274290374341426419425911257432992266848 : Rat) / 382034571907539656180411769630227974331814566882047482509301634654869265)
def q11EdgeS003G036082E2LogH3 : Rat := ((110884571661620558550029584384993320075072831191 : Rat) / 766041002656885104083365536569672828918478106157)
def q11EdgeS003G036082E2LogH4 : Rat := ((1112255167011164828990420 : Rat) / 9874516504382701946569971)
def q11EdgeS003G036082E2LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G036082E2LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G036082E2LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G036082E2LogP1 : Rat := ((1676296280466438448689 : Rat) / 99742590953360625722929)
def q11EdgeS003G036082E2LogP2 : Rat := ((2809969219905616472990247980255400885818721 : Rat) / 9948584450089416936147604371034712063876339041)
def q11EdgeS003G036082E2LogP3 : Rat := ((4710340951552964528576888412239416891742371457852960642914106769 : Rat) / 992297589370232873195874726312280452809907965927396058465718531571089)
def q11EdgeS003G036082E2LogP4 : Rat := ((7895927016816978788464024619540489044860513928619348709754251845344147361606474075841 : Rat) / 98974332560560946381057394889325958455033155867577694885597159371237651463769073280780799681)
def q11EdgeS003G036082E2LogP5 : Rat := ((13235913089124762932626826584291115427904401763541937223440337974300836495196886959921842258314370973022449 : Rat) / 9871956367469912265343440961024265009408448513465866007694167142714301604851221781045386876141209839679543357585649)
def q11EdgeS003G036082E2LogP6 : Rat := ((22187311879876887328118024250521650444568529448807952572427664344758563030065518402712165021567216552272631223921162581131619361 : Rat) / 984654505869975296018690811726294163209935382662315586265155367360155115217924757860650968662865571697264314497816721383055421626660645921)
theorem q11EdgeS003G036082E2LogH6_exact : hsum (q11EdgeS003G036082E2LogY ^ 2) 6 0 = q11EdgeS003G036082E2LogH6 := by
  have hBridge1 : q11EdgeS003G036082E2LogY = N3.frac (40942597383) (315820504327) := rfl
  have hInt2 : (315820504327 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (315820504327 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (99742590953360625722929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (40942597383 : Int) * (40942597383 : Int) * (99742590953360625722929 : Int) = (1676296280466438448689 : Int) * 315820504327 * 315820504327 := rfl
  have hBridge6 : (q11EdgeS003G036082E2LogY * q11EdgeS003G036082E2LogY) = N3.frac (1676296280466438448689) (99742590953360625722929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G036082E2LogY ^ 2) = (q11EdgeS003G036082E2LogY * q11EdgeS003G036082E2LogY) := pow_two q11EdgeS003G036082E2LogY
  have hBridge8 : (q11EdgeS003G036082E2LogY ^ 2) = N3.frac (1676296280466438448689) (99742590953360625722929) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G036082E2LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G036082E2LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G036082E2LogH5_exact : hsum (q11EdgeS003G036082E2LogY ^ 2) 5 1 = q11EdgeS003G036082E2LogH5 := by
  have hBridge1 : q11EdgeS003G036082E2LogY = N3.frac (40942597383) (315820504327) := rfl
  have hInt2 : (315820504327 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (315820504327 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (99742590953360625722929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (40942597383 : Int) * (40942597383 : Int) * (99742590953360625722929 : Int) = (1676296280466438448689 : Int) * 315820504327 * 315820504327 := rfl
  have hBridge6 : (q11EdgeS003G036082E2LogY * q11EdgeS003G036082E2LogY) = N3.frac (1676296280466438448689) (99742590953360625722929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G036082E2LogY ^ 2) = (q11EdgeS003G036082E2LogY * q11EdgeS003G036082E2LogY) := pow_two q11EdgeS003G036082E2LogY
  have hBridge8 : (q11EdgeS003G036082E2LogY ^ 2) = N3.frac (1676296280466438448689) (99742590953360625722929) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G036082E2LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G036082E2LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (99742590953360625722929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1676296280466438448689 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 99742590953360625722929 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G036082E2LogY ^ 2) * q11EdgeS003G036082E2LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G036082E2LogY ^ 2) * q11EdgeS003G036082E2LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G036082E2LogY ^ 2) * q11EdgeS003G036082E2LogH6)) = q11EdgeS003G036082E2LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G036082E2LogY ^ 2) 5 0 q11EdgeS003G036082E2LogH6 q11EdgeS003G036082E2LogH5 q11EdgeS003G036082E2LogH6_exact hBridge32
theorem q11EdgeS003G036082E2LogH4_exact : hsum (q11EdgeS003G036082E2LogY ^ 2) 4 2 = q11EdgeS003G036082E2LogH4 := by
  have hBridge1 : q11EdgeS003G036082E2LogY = N3.frac (40942597383) (315820504327) := rfl
  have hInt2 : (315820504327 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (315820504327 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (99742590953360625722929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (40942597383 : Int) * (40942597383 : Int) * (99742590953360625722929 : Int) = (1676296280466438448689 : Int) * 315820504327 * 315820504327 := rfl
  have hBridge6 : (q11EdgeS003G036082E2LogY * q11EdgeS003G036082E2LogY) = N3.frac (1676296280466438448689) (99742590953360625722929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G036082E2LogY ^ 2) = (q11EdgeS003G036082E2LogY * q11EdgeS003G036082E2LogY) := pow_two q11EdgeS003G036082E2LogY
  have hBridge8 : (q11EdgeS003G036082E2LogY ^ 2) = N3.frac (1676296280466438448689) (99742590953360625722929) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G036082E2LogH4 = N3.frac (1112255167011164828990420) (9874516504382701946569971) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G036082E2LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (99742590953360625722929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1097168500486966882952219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1676296280466438448689 : Int) * (1 : Int) * (1097168500486966882952219 : Int) = (1676296280466438448689 : Int) * 99742590953360625722929 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G036082E2LogY ^ 2) * q11EdgeS003G036082E2LogH5) = N3.frac (1676296280466438448689) (1097168500486966882952219) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1097168500486966882952219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (9874516504382701946569971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1097168500486966882952219 + (1676296280466438448689 : Int) * 9) * (9874516504382701946569971 : Int) = (1112255167011164828990420 : Int) * 9 * 1097168500486966882952219 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G036082E2LogY ^ 2) * q11EdgeS003G036082E2LogH5)) = N3.frac (1112255167011164828990420) (9874516504382701946569971) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (9874516504382701946569971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (9874516504382701946569971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1112255167011164828990420 : Int) * 9874516504382701946569971 = (1112255167011164828990420 : Int) * 9874516504382701946569971 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G036082E2LogY ^ 2) * q11EdgeS003G036082E2LogH5)) = q11EdgeS003G036082E2LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G036082E2LogY ^ 2) 4 1 q11EdgeS003G036082E2LogH5 q11EdgeS003G036082E2LogH4 q11EdgeS003G036082E2LogH5_exact hBridge32
theorem q11EdgeS003G036082E2LogH3_exact : hsum (q11EdgeS003G036082E2LogY ^ 2) 3 3 = q11EdgeS003G036082E2LogH3 := by
  have hBridge1 : q11EdgeS003G036082E2LogY = N3.frac (40942597383) (315820504327) := rfl
  have hInt2 : (315820504327 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (315820504327 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (99742590953360625722929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (40942597383 : Int) * (40942597383 : Int) * (99742590953360625722929 : Int) = (1676296280466438448689 : Int) * 315820504327 * 315820504327 := rfl
  have hBridge6 : (q11EdgeS003G036082E2LogY * q11EdgeS003G036082E2LogY) = N3.frac (1676296280466438448689) (99742590953360625722929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G036082E2LogY ^ 2) = (q11EdgeS003G036082E2LogY * q11EdgeS003G036082E2LogY) := pow_two q11EdgeS003G036082E2LogY
  have hBridge8 : (q11EdgeS003G036082E2LogY ^ 2) = N3.frac (1676296280466438448689) (99742590953360625722929) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G036082E2LogH3 = N3.frac (110884571661620558550029584384993320075072831191) (766041002656885104083365536569672828918478106157) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G036082E2LogH4 = N3.frac (1112255167011164828990420) (9874516504382701946569971) := rfl
  have hInt19 : (99742590953360625722929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (9874516504382701946569971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (109434428950983586297623648081381832702639729451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1676296280466438448689 : Int) * (1112255167011164828990420 : Int) * (109434428950983586297623648081381832702639729451 : Int) = (207163244376710321772276614801641053204728820 : Int) * 99742590953360625722929 * 9874516504382701946569971 := rfl
  have hBridge23 : ((q11EdgeS003G036082E2LogY ^ 2) * q11EdgeS003G036082E2LogH4) = N3.frac (207163244376710321772276614801641053204728820) (109434428950983586297623648081381832702639729451) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (109434428950983586297623648081381832702639729451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (766041002656885104083365536569672828918478106157 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 109434428950983586297623648081381832702639729451 + (207163244376710321772276614801641053204728820 : Int) * 7) * (766041002656885104083365536569672828918478106157 : Int) = (110884571661620558550029584384993320075072831191 : Int) * 7 * 109434428950983586297623648081381832702639729451 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G036082E2LogY ^ 2) * q11EdgeS003G036082E2LogH4)) = N3.frac (110884571661620558550029584384993320075072831191) (766041002656885104083365536569672828918478106157) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (766041002656885104083365536569672828918478106157 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (766041002656885104083365536569672828918478106157 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (110884571661620558550029584384993320075072831191 : Int) * 766041002656885104083365536569672828918478106157 = (110884571661620558550029584384993320075072831191 : Int) * 766041002656885104083365536569672828918478106157 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G036082E2LogY ^ 2) * q11EdgeS003G036082E2LogH4)) = q11EdgeS003G036082E2LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G036082E2LogY ^ 2) 3 2 q11EdgeS003G036082E2LogH4 q11EdgeS003G036082E2LogH3 q11EdgeS003G036082E2LogH4_exact hBridge32
theorem q11EdgeS003G036082E2LogH2_exact : hsum (q11EdgeS003G036082E2LogY ^ 2) 2 4 = q11EdgeS003G036082E2LogH2 := by
  have hBridge1 : q11EdgeS003G036082E2LogY = N3.frac (40942597383) (315820504327) := rfl
  have hInt2 : (315820504327 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (315820504327 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (99742590953360625722929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (40942597383 : Int) * (40942597383 : Int) * (99742590953360625722929 : Int) = (1676296280466438448689 : Int) * 315820504327 * 315820504327 := rfl
  have hBridge6 : (q11EdgeS003G036082E2LogY * q11EdgeS003G036082E2LogY) = N3.frac (1676296280466438448689) (99742590953360625722929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G036082E2LogY ^ 2) = (q11EdgeS003G036082E2LogY * q11EdgeS003G036082E2LogY) := pow_two q11EdgeS003G036082E2LogY
  have hBridge8 : (q11EdgeS003G036082E2LogY ^ 2) = N3.frac (1676296280466438448689) (99742590953360625722929) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G036082E2LogH2 = N3.frac (77336291356695375179373990578867274290374341426419425911257432992266848) (382034571907539656180411769630227974331814566882047482509301634654869265) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G036082E2LogH3 = N3.frac (110884571661620558550029584384993320075072831191) (766041002656885104083365536569672828918478106157) := rfl
  have hInt19 : (99742590953360625722929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (766041002656885104083365536569672828918478106157 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (76406914381507931236082353926045594866362913376409496501860326930973853 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1676296280466438448689 : Int) * (110884571661620558550029584384993320075072831191 : Int) * (76406914381507931236082353926045594866362913376409496501860326930973853 : Int) = (185875395037488788658327330564335884802285610001985881879421212258599 : Int) * 99742590953360625722929 * 766041002656885104083365536569672828918478106157 := rfl
  have hBridge23 : ((q11EdgeS003G036082E2LogY ^ 2) * q11EdgeS003G036082E2LogH3) = N3.frac (185875395037488788658327330564335884802285610001985881879421212258599) (76406914381507931236082353926045594866362913376409496501860326930973853) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (76406914381507931236082353926045594866362913376409496501860326930973853 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (382034571907539656180411769630227974331814566882047482509301634654869265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 76406914381507931236082353926045594866362913376409496501860326930973853 + (185875395037488788658327330564335884802285610001985881879421212258599 : Int) * 5) * (382034571907539656180411769630227974331814566882047482509301634654869265 : Int) = (77336291356695375179373990578867274290374341426419425911257432992266848 : Int) * 5 * 76406914381507931236082353926045594866362913376409496501860326930973853 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G036082E2LogY ^ 2) * q11EdgeS003G036082E2LogH3)) = N3.frac (77336291356695375179373990578867274290374341426419425911257432992266848) (382034571907539656180411769630227974331814566882047482509301634654869265) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (382034571907539656180411769630227974331814566882047482509301634654869265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (382034571907539656180411769630227974331814566882047482509301634654869265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (77336291356695375179373990578867274290374341426419425911257432992266848 : Int) * 382034571907539656180411769630227974331814566882047482509301634654869265 = (77336291356695375179373990578867274290374341426419425911257432992266848 : Int) * 382034571907539656180411769630227974331814566882047482509301634654869265 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G036082E2LogY ^ 2) * q11EdgeS003G036082E2LogH3)) = q11EdgeS003G036082E2LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G036082E2LogY ^ 2) 2 3 q11EdgeS003G036082E2LogH3 q11EdgeS003G036082E2LogH2 q11EdgeS003G036082E2LogH3_exact hBridge32
theorem q11EdgeS003G036082E2LogH1_exact : hsum (q11EdgeS003G036082E2LogY ^ 2) 1 5 = q11EdgeS003G036082E2LogH1 := by
  have hBridge1 : q11EdgeS003G036082E2LogY = N3.frac (40942597383) (315820504327) := rfl
  have hInt2 : (315820504327 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (315820504327 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (99742590953360625722929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (40942597383 : Int) * (40942597383 : Int) * (99742590953360625722929 : Int) = (1676296280466438448689 : Int) * 315820504327 * 315820504327 := rfl
  have hBridge6 : (q11EdgeS003G036082E2LogY * q11EdgeS003G036082E2LogY) = N3.frac (1676296280466438448689) (99742590953360625722929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G036082E2LogY ^ 2) = (q11EdgeS003G036082E2LogY * q11EdgeS003G036082E2LogY) := pow_two q11EdgeS003G036082E2LogY
  have hBridge8 : (q11EdgeS003G036082E2LogY ^ 2) = N3.frac (1676296280466438448689) (99742590953360625722929) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G036082E2LogH1 = N3.frac (38494033648454856047529596421655448898535133911619579046499323006454057033438969480844539164001) (114315354107447893070121291097171482015563295027052237592864719073779487440653279639301823631555) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G036082E2LogH2 = N3.frac (77336291356695375179373990578867274290374341426419425911257432992266848) (382034571907539656180411769630227974331814566882047482509301634654869265) := rfl
  have hInt19 : (99742590953360625722929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (382034571907539656180411769630227974331814566882047482509301634654869265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (38105118035815964356707097032390494005187765009017412530954906357926495813551093213100607877185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1676296280466438448689 : Int) * (77336291356695375179373990578867274290374341426419425911257432992266848 : Int) * (38105118035815964356707097032390494005187765009017412530954906357926495813551093213100607877185 : Int) = (129638537546297230274166463088318297782456300867388838514805549509187073295958755914643762272 : Int) * 99742590953360625722929 * 382034571907539656180411769630227974331814566882047482509301634654869265 := rfl
  have hBridge23 : ((q11EdgeS003G036082E2LogY ^ 2) * q11EdgeS003G036082E2LogH2) = N3.frac (129638537546297230274166463088318297782456300867388838514805549509187073295958755914643762272) (38105118035815964356707097032390494005187765009017412530954906357926495813551093213100607877185) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (38105118035815964356707097032390494005187765009017412530954906357926495813551093213100607877185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (114315354107447893070121291097171482015563295027052237592864719073779487440653279639301823631555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 38105118035815964356707097032390494005187765009017412530954906357926495813551093213100607877185 + (129638537546297230274166463088318297782456300867388838514805549509187073295958755914643762272 : Int) * 3) * (114315354107447893070121291097171482015563295027052237592864719073779487440653279639301823631555 : Int) = (38494033648454856047529596421655448898535133911619579046499323006454057033438969480844539164001 : Int) * 3 * 38105118035815964356707097032390494005187765009017412530954906357926495813551093213100607877185 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G036082E2LogY ^ 2) * q11EdgeS003G036082E2LogH2)) = N3.frac (38494033648454856047529596421655448898535133911619579046499323006454057033438969480844539164001) (114315354107447893070121291097171482015563295027052237592864719073779487440653279639301823631555) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (114315354107447893070121291097171482015563295027052237592864719073779487440653279639301823631555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (114315354107447893070121291097171482015563295027052237592864719073779487440653279639301823631555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (38494033648454856047529596421655448898535133911619579046499323006454057033438969480844539164001 : Int) * 114315354107447893070121291097171482015563295027052237592864719073779487440653279639301823631555 = (38494033648454856047529596421655448898535133911619579046499323006454057033438969480844539164001 : Int) * 114315354107447893070121291097171482015563295027052237592864719073779487440653279639301823631555 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G036082E2LogY ^ 2) * q11EdgeS003G036082E2LogH2)) = q11EdgeS003G036082E2LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G036082E2LogY ^ 2) 1 4 q11EdgeS003G036082E2LogH2 q11EdgeS003G036082E2LogH1 q11EdgeS003G036082E2LogH2_exact hBridge32
theorem q11EdgeS003G036082E2LogH0_exact : hsum (q11EdgeS003G036082E2LogY ^ 2) 0 6 = q11EdgeS003G036082E2LogH0 := by
  have hBridge1 : q11EdgeS003G036082E2LogY = N3.frac (40942597383) (315820504327) := rfl
  have hInt2 : (315820504327 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (315820504327 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (99742590953360625722929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (40942597383 : Int) * (40942597383 : Int) * (99742590953360625722929 : Int) = (1676296280466438448689 : Int) * 315820504327 * 315820504327 := rfl
  have hBridge6 : (q11EdgeS003G036082E2LogY * q11EdgeS003G036082E2LogY) = N3.frac (1676296280466438448689) (99742590953360625722929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G036082E2LogY ^ 2) = (q11EdgeS003G036082E2LogY * q11EdgeS003G036082E2LogY) := pow_two q11EdgeS003G036082E2LogY
  have hBridge8 : (q11EdgeS003G036082E2LogY ^ 2) = N3.frac (1676296280466438448689) (99742590953360625722929) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G036082E2LogH0 = N3.frac (3822212336617601155583617041830402313767611262862640543214624841631741353139480631717540892175143497865128769801956428) (3800703201475916222157224769994342028622252677684358412962254349945006117867720385702473947314365788276624192670474865) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G036082E2LogH1 = N3.frac (38494033648454856047529596421655448898535133911619579046499323006454057033438969480844539164001) (114315354107447893070121291097171482015563295027052237592864719073779487440653279639301823631555) := rfl
  have hInt19 : (99742590953360625722929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (114315354107447893070121291097171482015563295027052237592864719073779487440653279639301823631555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3800703201475916222157224769994342028622252677684358412962254349945006117867720385702473947314365788276624192670474865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1676296280466438448689 : Int) * (38494033648454856047529596421655448898535133911619579046499323006454057033438969480844539164001 : Int) * (3800703201475916222157224769994342028622252677684358412962254349945006117867720385702473947314365788276624192670474865 : Int) = (21509135141684933426392271836060285145358585178282130252370491686735235271760246015066944860777709588504577131481563 : Int) * 99742590953360625722929 * 114315354107447893070121291097171482015563295027052237592864719073779487440653279639301823631555 := rfl
  have hBridge23 : ((q11EdgeS003G036082E2LogY ^ 2) * q11EdgeS003G036082E2LogH1) = N3.frac (21509135141684933426392271836060285145358585178282130252370491686735235271760246015066944860777709588504577131481563) (3800703201475916222157224769994342028622252677684358412962254349945006117867720385702473947314365788276624192670474865) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3800703201475916222157224769994342028622252677684358412962254349945006117867720385702473947314365788276624192670474865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (3800703201475916222157224769994342028622252677684358412962254349945006117867720385702473947314365788276624192670474865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3800703201475916222157224769994342028622252677684358412962254349945006117867720385702473947314365788276624192670474865 + (21509135141684933426392271836060285145358585178282130252370491686735235271760246015066944860777709588504577131481563 : Int) * 1) * (3800703201475916222157224769994342028622252677684358412962254349945006117867720385702473947314365788276624192670474865 : Int) = (3822212336617601155583617041830402313767611262862640543214624841631741353139480631717540892175143497865128769801956428 : Int) * 1 * 3800703201475916222157224769994342028622252677684358412962254349945006117867720385702473947314365788276624192670474865 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G036082E2LogY ^ 2) * q11EdgeS003G036082E2LogH1)) = N3.frac (3822212336617601155583617041830402313767611262862640543214624841631741353139480631717540892175143497865128769801956428) (3800703201475916222157224769994342028622252677684358412962254349945006117867720385702473947314365788276624192670474865) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (3800703201475916222157224769994342028622252677684358412962254349945006117867720385702473947314365788276624192670474865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3800703201475916222157224769994342028622252677684358412962254349945006117867720385702473947314365788276624192670474865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3822212336617601155583617041830402313767611262862640543214624841631741353139480631717540892175143497865128769801956428 : Int) * 3800703201475916222157224769994342028622252677684358412962254349945006117867720385702473947314365788276624192670474865 = (3822212336617601155583617041830402313767611262862640543214624841631741353139480631717540892175143497865128769801956428 : Int) * 3800703201475916222157224769994342028622252677684358412962254349945006117867720385702473947314365788276624192670474865 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G036082E2LogY ^ 2) * q11EdgeS003G036082E2LogH1)) = q11EdgeS003G036082E2LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G036082E2LogY ^ 2) 0 5 q11EdgeS003G036082E2LogH1 q11EdgeS003G036082E2LogH0 q11EdgeS003G036082E2LogH1_exact hBridge32
theorem q11EdgeS003G036082E2LogP0_exact : (q11EdgeS003G036082E2LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G036082E2LogP0 := by
  have hBridge1 : q11EdgeS003G036082E2LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G036082E2LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G036082E2LogP1_exact : (q11EdgeS003G036082E2LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G036082E2LogP1 := by
  have hBridge1 : q11EdgeS003G036082E2LogP1 = N3.frac (1676296280466438448689) (99742590953360625722929) := rfl
  have hBridge2 : q11EdgeS003G036082E2LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G036082E2LogY = N3.frac (40942597383) (315820504327) := rfl
  have hInt4 : (315820504327 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (315820504327 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (99742590953360625722929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (40942597383 : Int) * (40942597383 : Int) * (99742590953360625722929 : Int) = (1676296280466438448689 : Int) * 315820504327 * 315820504327 := rfl
  have hBridge8 : (q11EdgeS003G036082E2LogY * q11EdgeS003G036082E2LogY) = N3.frac (1676296280466438448689) (99742590953360625722929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G036082E2LogY ^ 2) = (q11EdgeS003G036082E2LogY * q11EdgeS003G036082E2LogY) := pow_two q11EdgeS003G036082E2LogY
  have hBridge10 : (q11EdgeS003G036082E2LogY ^ 2) = N3.frac (1676296280466438448689) (99742590953360625722929) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (99742590953360625722929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (99742590953360625722929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (1676296280466438448689 : Int) * (99742590953360625722929 : Int) = (1676296280466438448689 : Int) * 1 * 99742590953360625722929 := rfl
  have hBridge15 : (q11EdgeS003G036082E2LogP0 * (q11EdgeS003G036082E2LogY ^ 2)) = N3.frac (1676296280466438448689) (99742590953360625722929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (99742590953360625722929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (99742590953360625722929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1676296280466438448689 : Int) * 99742590953360625722929 = (1676296280466438448689 : Int) * 99742590953360625722929 := rfl
  have hBridge19 : (q11EdgeS003G036082E2LogP0 * (q11EdgeS003G036082E2LogY ^ 2)) = q11EdgeS003G036082E2LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G036082E2LogY ^ 2) 0 q11EdgeS003G036082E2LogP0 q11EdgeS003G036082E2LogP1 q11EdgeS003G036082E2LogP0_exact hBridge19
theorem q11EdgeS003G036082E2LogP2_exact : (q11EdgeS003G036082E2LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G036082E2LogP2 := by
  have hBridge1 : q11EdgeS003G036082E2LogP2 = N3.frac (2809969219905616472990247980255400885818721) (9948584450089416936147604371034712063876339041) := rfl
  have hBridge2 : q11EdgeS003G036082E2LogP1 = N3.frac (1676296280466438448689) (99742590953360625722929) := rfl
  have hBridge3 : q11EdgeS003G036082E2LogY = N3.frac (40942597383) (315820504327) := rfl
  have hInt4 : (315820504327 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (315820504327 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (99742590953360625722929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (40942597383 : Int) * (40942597383 : Int) * (99742590953360625722929 : Int) = (1676296280466438448689 : Int) * 315820504327 * 315820504327 := rfl
  have hBridge8 : (q11EdgeS003G036082E2LogY * q11EdgeS003G036082E2LogY) = N3.frac (1676296280466438448689) (99742590953360625722929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G036082E2LogY ^ 2) = (q11EdgeS003G036082E2LogY * q11EdgeS003G036082E2LogY) := pow_two q11EdgeS003G036082E2LogY
  have hBridge10 : (q11EdgeS003G036082E2LogY ^ 2) = N3.frac (1676296280466438448689) (99742590953360625722929) := hBridge9.trans hBridge8
  have hInt11 : (99742590953360625722929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (99742590953360625722929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (9948584450089416936147604371034712063876339041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1676296280466438448689 : Int) * (1676296280466438448689 : Int) * (9948584450089416936147604371034712063876339041 : Int) = (2809969219905616472990247980255400885818721 : Int) * 99742590953360625722929 * 99742590953360625722929 := rfl
  have hBridge15 : (q11EdgeS003G036082E2LogP1 * (q11EdgeS003G036082E2LogY ^ 2)) = N3.frac (2809969219905616472990247980255400885818721) (9948584450089416936147604371034712063876339041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (9948584450089416936147604371034712063876339041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (9948584450089416936147604371034712063876339041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2809969219905616472990247980255400885818721 : Int) * 9948584450089416936147604371034712063876339041 = (2809969219905616472990247980255400885818721 : Int) * 9948584450089416936147604371034712063876339041 := rfl
  have hBridge19 : (q11EdgeS003G036082E2LogP1 * (q11EdgeS003G036082E2LogY ^ 2)) = q11EdgeS003G036082E2LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G036082E2LogY ^ 2) 1 q11EdgeS003G036082E2LogP1 q11EdgeS003G036082E2LogP2 q11EdgeS003G036082E2LogP1_exact hBridge19
theorem q11EdgeS003G036082E2LogP3_exact : (q11EdgeS003G036082E2LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G036082E2LogP3 := by
  have hBridge1 : q11EdgeS003G036082E2LogP3 = N3.frac (4710340951552964528576888412239416891742371457852960642914106769) (992297589370232873195874726312280452809907965927396058465718531571089) := rfl
  have hBridge2 : q11EdgeS003G036082E2LogP2 = N3.frac (2809969219905616472990247980255400885818721) (9948584450089416936147604371034712063876339041) := rfl
  have hBridge3 : q11EdgeS003G036082E2LogY = N3.frac (40942597383) (315820504327) := rfl
  have hInt4 : (315820504327 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (315820504327 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (99742590953360625722929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (40942597383 : Int) * (40942597383 : Int) * (99742590953360625722929 : Int) = (1676296280466438448689 : Int) * 315820504327 * 315820504327 := rfl
  have hBridge8 : (q11EdgeS003G036082E2LogY * q11EdgeS003G036082E2LogY) = N3.frac (1676296280466438448689) (99742590953360625722929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G036082E2LogY ^ 2) = (q11EdgeS003G036082E2LogY * q11EdgeS003G036082E2LogY) := pow_two q11EdgeS003G036082E2LogY
  have hBridge10 : (q11EdgeS003G036082E2LogY ^ 2) = N3.frac (1676296280466438448689) (99742590953360625722929) := hBridge9.trans hBridge8
  have hInt11 : (9948584450089416936147604371034712063876339041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (99742590953360625722929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (992297589370232873195874726312280452809907965927396058465718531571089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2809969219905616472990247980255400885818721 : Int) * (1676296280466438448689 : Int) * (992297589370232873195874726312280452809907965927396058465718531571089 : Int) = (4710340951552964528576888412239416891742371457852960642914106769 : Int) * 9948584450089416936147604371034712063876339041 * 99742590953360625722929 := rfl
  have hBridge15 : (q11EdgeS003G036082E2LogP2 * (q11EdgeS003G036082E2LogY ^ 2)) = N3.frac (4710340951552964528576888412239416891742371457852960642914106769) (992297589370232873195874726312280452809907965927396058465718531571089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (992297589370232873195874726312280452809907965927396058465718531571089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (992297589370232873195874726312280452809907965927396058465718531571089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (4710340951552964528576888412239416891742371457852960642914106769 : Int) * 992297589370232873195874726312280452809907965927396058465718531571089 = (4710340951552964528576888412239416891742371457852960642914106769 : Int) * 992297589370232873195874726312280452809907965927396058465718531571089 := rfl
  have hBridge19 : (q11EdgeS003G036082E2LogP2 * (q11EdgeS003G036082E2LogY ^ 2)) = q11EdgeS003G036082E2LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G036082E2LogY ^ 2) 2 q11EdgeS003G036082E2LogP2 q11EdgeS003G036082E2LogP3 q11EdgeS003G036082E2LogP2_exact hBridge19
theorem q11EdgeS003G036082E2LogP4_exact : (q11EdgeS003G036082E2LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G036082E2LogP4 := by
  have hBridge1 : q11EdgeS003G036082E2LogP4 = N3.frac (7895927016816978788464024619540489044860513928619348709754251845344147361606474075841) (98974332560560946381057394889325958455033155867577694885597159371237651463769073280780799681) := rfl
  have hBridge2 : q11EdgeS003G036082E2LogP3 = N3.frac (4710340951552964528576888412239416891742371457852960642914106769) (992297589370232873195874726312280452809907965927396058465718531571089) := rfl
  have hBridge3 : q11EdgeS003G036082E2LogY = N3.frac (40942597383) (315820504327) := rfl
  have hInt4 : (315820504327 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (315820504327 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (99742590953360625722929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (40942597383 : Int) * (40942597383 : Int) * (99742590953360625722929 : Int) = (1676296280466438448689 : Int) * 315820504327 * 315820504327 := rfl
  have hBridge8 : (q11EdgeS003G036082E2LogY * q11EdgeS003G036082E2LogY) = N3.frac (1676296280466438448689) (99742590953360625722929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G036082E2LogY ^ 2) = (q11EdgeS003G036082E2LogY * q11EdgeS003G036082E2LogY) := pow_two q11EdgeS003G036082E2LogY
  have hBridge10 : (q11EdgeS003G036082E2LogY ^ 2) = N3.frac (1676296280466438448689) (99742590953360625722929) := hBridge9.trans hBridge8
  have hInt11 : (992297589370232873195874726312280452809907965927396058465718531571089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (99742590953360625722929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (98974332560560946381057394889325958455033155867577694885597159371237651463769073280780799681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4710340951552964528576888412239416891742371457852960642914106769 : Int) * (1676296280466438448689 : Int) * (98974332560560946381057394889325958455033155867577694885597159371237651463769073280780799681 : Int) = (7895927016816978788464024619540489044860513928619348709754251845344147361606474075841 : Int) * 992297589370232873195874726312280452809907965927396058465718531571089 * 99742590953360625722929 := rfl
  have hBridge15 : (q11EdgeS003G036082E2LogP3 * (q11EdgeS003G036082E2LogY ^ 2)) = N3.frac (7895927016816978788464024619540489044860513928619348709754251845344147361606474075841) (98974332560560946381057394889325958455033155867577694885597159371237651463769073280780799681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (98974332560560946381057394889325958455033155867577694885597159371237651463769073280780799681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (98974332560560946381057394889325958455033155867577694885597159371237651463769073280780799681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (7895927016816978788464024619540489044860513928619348709754251845344147361606474075841 : Int) * 98974332560560946381057394889325958455033155867577694885597159371237651463769073280780799681 = (7895927016816978788464024619540489044860513928619348709754251845344147361606474075841 : Int) * 98974332560560946381057394889325958455033155867577694885597159371237651463769073280780799681 := rfl
  have hBridge19 : (q11EdgeS003G036082E2LogP3 * (q11EdgeS003G036082E2LogY ^ 2)) = q11EdgeS003G036082E2LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G036082E2LogY ^ 2) 3 q11EdgeS003G036082E2LogP3 q11EdgeS003G036082E2LogP4 q11EdgeS003G036082E2LogP3_exact hBridge19
theorem q11EdgeS003G036082E2LogP5_exact : (q11EdgeS003G036082E2LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G036082E2LogP5 := by
  have hBridge1 : q11EdgeS003G036082E2LogP5 = N3.frac (13235913089124762932626826584291115427904401763541937223440337974300836495196886959921842258314370973022449) (9871956367469912265343440961024265009408448513465866007694167142714301604851221781045386876141209839679543357585649) := rfl
  have hBridge2 : q11EdgeS003G036082E2LogP4 = N3.frac (7895927016816978788464024619540489044860513928619348709754251845344147361606474075841) (98974332560560946381057394889325958455033155867577694885597159371237651463769073280780799681) := rfl
  have hBridge3 : q11EdgeS003G036082E2LogY = N3.frac (40942597383) (315820504327) := rfl
  have hInt4 : (315820504327 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (315820504327 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (99742590953360625722929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (40942597383 : Int) * (40942597383 : Int) * (99742590953360625722929 : Int) = (1676296280466438448689 : Int) * 315820504327 * 315820504327 := rfl
  have hBridge8 : (q11EdgeS003G036082E2LogY * q11EdgeS003G036082E2LogY) = N3.frac (1676296280466438448689) (99742590953360625722929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G036082E2LogY ^ 2) = (q11EdgeS003G036082E2LogY * q11EdgeS003G036082E2LogY) := pow_two q11EdgeS003G036082E2LogY
  have hBridge10 : (q11EdgeS003G036082E2LogY ^ 2) = N3.frac (1676296280466438448689) (99742590953360625722929) := hBridge9.trans hBridge8
  have hInt11 : (98974332560560946381057394889325958455033155867577694885597159371237651463769073280780799681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (99742590953360625722929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (9871956367469912265343440961024265009408448513465866007694167142714301604851221781045386876141209839679543357585649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7895927016816978788464024619540489044860513928619348709754251845344147361606474075841 : Int) * (1676296280466438448689 : Int) * (9871956367469912265343440961024265009408448513465866007694167142714301604851221781045386876141209839679543357585649 : Int) = (13235913089124762932626826584291115427904401763541937223440337974300836495196886959921842258314370973022449 : Int) * 98974332560560946381057394889325958455033155867577694885597159371237651463769073280780799681 * 99742590953360625722929 := rfl
  have hBridge15 : (q11EdgeS003G036082E2LogP4 * (q11EdgeS003G036082E2LogY ^ 2)) = N3.frac (13235913089124762932626826584291115427904401763541937223440337974300836495196886959921842258314370973022449) (9871956367469912265343440961024265009408448513465866007694167142714301604851221781045386876141209839679543357585649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (9871956367469912265343440961024265009408448513465866007694167142714301604851221781045386876141209839679543357585649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (9871956367469912265343440961024265009408448513465866007694167142714301604851221781045386876141209839679543357585649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (13235913089124762932626826584291115427904401763541937223440337974300836495196886959921842258314370973022449 : Int) * 9871956367469912265343440961024265009408448513465866007694167142714301604851221781045386876141209839679543357585649 = (13235913089124762932626826584291115427904401763541937223440337974300836495196886959921842258314370973022449 : Int) * 9871956367469912265343440961024265009408448513465866007694167142714301604851221781045386876141209839679543357585649 := rfl
  have hBridge19 : (q11EdgeS003G036082E2LogP4 * (q11EdgeS003G036082E2LogY ^ 2)) = q11EdgeS003G036082E2LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G036082E2LogY ^ 2) 4 q11EdgeS003G036082E2LogP4 q11EdgeS003G036082E2LogP5 q11EdgeS003G036082E2LogP4_exact hBridge19
theorem q11EdgeS003G036082E2LogP6_exact : (q11EdgeS003G036082E2LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G036082E2LogP6 := by
  have hBridge1 : q11EdgeS003G036082E2LogP6 = N3.frac (22187311879876887328118024250521650444568529448807952572427664344758563030065518402712165021567216552272631223921162581131619361) (984654505869975296018690811726294163209935382662315586265155367360155115217924757860650968662865571697264314497816721383055421626660645921) := rfl
  have hBridge2 : q11EdgeS003G036082E2LogP5 = N3.frac (13235913089124762932626826584291115427904401763541937223440337974300836495196886959921842258314370973022449) (9871956367469912265343440961024265009408448513465866007694167142714301604851221781045386876141209839679543357585649) := rfl
  have hBridge3 : q11EdgeS003G036082E2LogY = N3.frac (40942597383) (315820504327) := rfl
  have hInt4 : (315820504327 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (315820504327 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (99742590953360625722929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (40942597383 : Int) * (40942597383 : Int) * (99742590953360625722929 : Int) = (1676296280466438448689 : Int) * 315820504327 * 315820504327 := rfl
  have hBridge8 : (q11EdgeS003G036082E2LogY * q11EdgeS003G036082E2LogY) = N3.frac (1676296280466438448689) (99742590953360625722929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G036082E2LogY ^ 2) = (q11EdgeS003G036082E2LogY * q11EdgeS003G036082E2LogY) := pow_two q11EdgeS003G036082E2LogY
  have hBridge10 : (q11EdgeS003G036082E2LogY ^ 2) = N3.frac (1676296280466438448689) (99742590953360625722929) := hBridge9.trans hBridge8
  have hInt11 : (9871956367469912265343440961024265009408448513465866007694167142714301604851221781045386876141209839679543357585649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (99742590953360625722929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (984654505869975296018690811726294163209935382662315586265155367360155115217924757860650968662865571697264314497816721383055421626660645921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (13235913089124762932626826584291115427904401763541937223440337974300836495196886959921842258314370973022449 : Int) * (1676296280466438448689 : Int) * (984654505869975296018690811726294163209935382662315586265155367360155115217924757860650968662865571697264314497816721383055421626660645921 : Int) = (22187311879876887328118024250521650444568529448807952572427664344758563030065518402712165021567216552272631223921162581131619361 : Int) * 9871956367469912265343440961024265009408448513465866007694167142714301604851221781045386876141209839679543357585649 * 99742590953360625722929 := rfl
  have hBridge15 : (q11EdgeS003G036082E2LogP5 * (q11EdgeS003G036082E2LogY ^ 2)) = N3.frac (22187311879876887328118024250521650444568529448807952572427664344758563030065518402712165021567216552272631223921162581131619361) (984654505869975296018690811726294163209935382662315586265155367360155115217924757860650968662865571697264314497816721383055421626660645921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (984654505869975296018690811726294163209935382662315586265155367360155115217924757860650968662865571697264314497816721383055421626660645921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (984654505869975296018690811726294163209935382662315586265155367360155115217924757860650968662865571697264314497816721383055421626660645921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (22187311879876887328118024250521650444568529448807952572427664344758563030065518402712165021567216552272631223921162581131619361 : Int) * 984654505869975296018690811726294163209935382662315586265155367360155115217924757860650968662865571697264314497816721383055421626660645921 = (22187311879876887328118024250521650444568529448807952572427664344758563030065518402712165021567216552272631223921162581131619361 : Int) * 984654505869975296018690811726294163209935382662315586265155367360155115217924757860650968662865571697264314497816721383055421626660645921 := rfl
  have hBridge19 : (q11EdgeS003G036082E2LogP5 * (q11EdgeS003G036082E2LogY ^ 2)) = q11EdgeS003G036082E2LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G036082E2LogY ^ 2) 5 q11EdgeS003G036082E2LogP5 q11EdgeS003G036082E2LogP6 q11EdgeS003G036082E2LogP5_exact hBridge19
def q11EdgeS003G036082E2LogPositive : QI := ⟨((-1237554657983 : Rat) / 1099511627776), ((-77347166123 : Rat) / 68719476736)⟩
theorem q11EdgeS003G036082E2LogPositive_exact : logPos q11EdgeS003G036082E2LogArgument q11EdgeS003G036082E2LogK = q11EdgeS003G036082E2LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G036082E2LogArgument q11EdgeS003G036082E2LogK q11EdgeS003G036082E2LogDown q11EdgeS003G036082E2LogUp q11EdgeS003G036082E2LogY q11EdgeS003G036082E2LogH0 q11EdgeS003G036082E2LogP6 q11EdgeS003G036082E2LogPositive
    q11EdgeS003G036082E2LogDown_exact q11EdgeS003G036082E2LogUp_exact q11EdgeS003G036082E2LogY_exact q11EdgeS003G036082E2LogH0_exact q11EdgeS003G036082E2LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G036082E2LogDown = N3.frac (178381550855) (137438953472) := rfl
  have hBridge5 : q11EdgeS003G036082E2LogUp = N3.frac (1427052406841) (1099511627776) := rfl
  have hBridge6 : q11EdgeS003G036082E2LogY = N3.frac (40942597383) (315820504327) := rfl
  have hBridge7 : q11EdgeS003G036082E2LogH0 = N3.frac (3822212336617601155583617041830402313767611262862640543214624841631741353139480631717540892175143497865128769801956428) (3800703201475916222157224769994342028622252677684358412962254349945006117867720385702473947314365788276624192670474865) := rfl
  have hBridge8 : q11EdgeS003G036082E2LogP6 = N3.frac (22187311879876887328118024250521650444568529448807952572427664344758563030065518402712165021567216552272631223921162581131619361) (984654505869975296018690811726294163209935382662315586265155367360155115217924757860650968662865571697264314497816721383055421626660645921) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (137438953472 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 137438953471 rfl
  have hInt11 : (0 : Int) * 137438953472 < (178381550855 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 178381550854 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G036082E2LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (315820504327 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 315820504326 rfl
  have hInt15 : (0 : Int) * 315820504327 ≤ (40942597383 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 40942597383 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS003G036082E2LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (315820504327 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3800703201475916222157224769994342028622252677684358412962254349945006117867720385702473947314365788276624192670474865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1200340001887367352026095298746309676416012109641100252501164502814481376860083858086374282212401430465678356714238588786877240855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (40942597383 : Int) * (3822212336617601155583617041830402313767611262862640543214624841631741353139480631717540892175143497865128769801956428 : Int) * (1200340001887367352026095298746309676416012109641100252501164502814481376860083858086374282212401430465678356714238588786877240855 : Int) = (156491300810470112144335574934519631301498945761041271793088797448318522974781378546137776527165515353342287257451590677312827924 : Int) * 315820504327 * 3800703201475916222157224769994342028622252677684358412962254349945006117867720385702473947314365788276624192670474865 := rfl
  have hBridge21 : (q11EdgeS003G036082E2LogY * q11EdgeS003G036082E2LogH0) = N3.frac (156491300810470112144335574934519631301498945761041271793088797448318522974781378546137776527165515353342287257451590677312827924) (1200340001887367352026095298746309676416012109641100252501164502814481376860083858086374282212401430465678356714238588786877240855) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1200340001887367352026095298746309676416012109641100252501164502814481376860083858086374282212401430465678356714238588786877240855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1200340001887367352026095298746309676416012109641100252501164502814481376860083858086374282212401430465678356714238588786877240855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (156491300810470112144335574934519631301498945761041271793088797448318522974781378546137776527165515353342287257451590677312827924 : Int) * (1200340001887367352026095298746309676416012109641100252501164502814481376860083858086374282212401430465678356714238588786877240855 : Int) = (312982601620940224288671149869039262602997891522082543586177594896637045949562757092275553054331030706684574514903181354625655848 : Int) * 1 * 1200340001887367352026095298746309676416012109641100252501164502814481376860083858086374282212401430465678356714238588786877240855 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS003G036082E2LogY * q11EdgeS003G036082E2LogH0)) = N3.frac (312982601620940224288671149869039262602997891522082543586177594896637045949562757092275553054331030706684574514903181354625655848) (1200340001887367352026095298746309676416012109641100252501164502814481376860083858086374282212401430465678356714238588786877240855) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (315820504327 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (984654505869975296018690811726294163209935382662315586265155367360155115217924757860650968662865571697264314497816721383055421626660645921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (310974082631708579875654047377679228111718241729494240391894042466695143133073789537890146511627277690435193170920414687610208210323587903653795400167 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (40942597383 : Int) * (22187311879876887328118024250521650444568529448807952572427664344758563030065518402712165021567216552272631223921162581131619361 : Int) * (310974082631708579875654047377679228111718241729494240391894042466695143133073789537890146511627277690435193170920414687610208210323587903653795400167 : Int) = (908406177308852257482390881994538261876632260374922911461465008158514352481601044073421427714282058971671713851038678092556964028230732263 : Int) * 315820504327 * 984654505869975296018690811726294163209935382662315586265155367360155115217924757860650968662865571697264314497816721383055421626660645921 := rfl
  have hBridge31 : (q11EdgeS003G036082E2LogY * q11EdgeS003G036082E2LogP6) = N3.frac (908406177308852257482390881994538261876632260374922911461465008158514352481601044073421427714282058971671713851038678092556964028230732263) (310974082631708579875654047377679228111718241729494240391894042466695143133073789537890146511627277690435193170920414687610208210323587903653795400167) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (315820504327 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (315820504327 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (99742590953360625722929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (40942597383 : Int) * (40942597383 : Int) * (99742590953360625722929 : Int) = (1676296280466438448689 : Int) * 315820504327 * 315820504327 := rfl
  have hBridge36 : (q11EdgeS003G036082E2LogY * q11EdgeS003G036082E2LogY) = N3.frac (1676296280466438448689) (99742590953360625722929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS003G036082E2LogY ^ 2) = (q11EdgeS003G036082E2LogY * q11EdgeS003G036082E2LogY) := pow_two q11EdgeS003G036082E2LogY
  have hBridge38 : (q11EdgeS003G036082E2LogY ^ 2) = N3.frac (1676296280466438448689) (99742590953360625722929) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (99742590953360625722929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (99742590953360625722929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 99742590953360625722929 - (1676296280466438448689 : Int) * 1) * (99742590953360625722929 : Int) = (98066294672894187274240 : Int) * 1 * 99742590953360625722929 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS003G036082E2LogY ^ 2)) = N3.frac (98066294672894187274240) (99742590953360625722929) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (310974082631708579875654047377679228111718241729494240391894042466695143133073789537890146511627277690435193170920414687610208210323587903653795400167 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (99742590953360625722929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (305747782682464757539096933164694175575361178031163324168009378222363366444713744551955249305049155258954482243490994726623911466704179773614608875520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (98066294672894187274240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (908406177308852257482390881994538261876632260374922911461465008158514352481601044073421427714282058971671713851038678092556964028230732263 : Int) * 99742590953360625722929 * (305747782682464757539096933164694175575361178031163324168009378222363366444713744551955249305049155258954482243490994726623911466704179773614608875520 : Int) = (908406177308852257482390881994538261876632260374922911461465008158514352481601044073421427714282058971671713851038678092556964028230732263 : Int) * 310974082631708579875654047377679228111718241729494240391894042466695143133073789537890146511627277690435193170920414687610208210323587903653795400167 * (98066294672894187274240 : Int) := rfl
  have hBridge49 : ((q11EdgeS003G036082E2LogY * q11EdgeS003G036082E2LogP6) / ((1 : Rat) - (q11EdgeS003G036082E2LogY ^ 2))) = N3.frac (908406177308852257482390881994538261876632260374922911461465008158514352481601044073421427714282058971671713851038678092556964028230732263) (305747782682464757539096933164694175575361178031163324168009378222363366444713744551955249305049155258954482243490994726623911466704179773614608875520) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (305747782682464757539096933164694175575361178031163324168009378222363366444713744551955249305049155258954482243490994726623911466704179773614608875520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (152873891341232378769548466582347087787680589015581662084004689111181683222356872275977624652524577629477241121745497363311955733352089886807304437760 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (908406177308852257482390881994538261876632260374922911461465008158514352481601044073421427714282058971671713851038678092556964028230732263 : Int) * (152873891341232378769548466582347087787680589015581662084004689111181683222356872275977624652524577629477241121745497363311955733352089886807304437760 : Int) = (908406177308852257482390881994538261876632260374922911461465008158514352481601044073421427714282058971671713851038678092556964028230732263 : Int) * 1 * 305747782682464757539096933164694175575361178031163324168009378222363366444713744551955249305049155258954482243490994726623911466704179773614608875520 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS003G036082E2LogY * q11EdgeS003G036082E2LogP6) / ((1 : Rat) - (q11EdgeS003G036082E2LogY ^ 2)))) = N3.frac (908406177308852257482390881994538261876632260374922911461465008158514352481601044073421427714282058971671713851038678092556964028230732263) (152873891341232378769548466582347087787680589015581662084004689111181683222356872275977624652524577629477241121745497363311955733352089886807304437760) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (-2 : Rat) = N3.frac (-2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (-2 : Int)
  have hBridge60 : (q11EdgeS003G036082E2LogK : Rat) = (-2 : Rat) := by simp only [q11EdgeS003G036082E2LogK, Int.cast_ofNat, Int.cast_neg]
  have hBridge61 : (q11EdgeS003G036082E2LogK : Rat) = N3.frac (-2) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (-2 : Int) * 1 < (0 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1 rfl
  have hBridge65 : (q11EdgeS003G036082E2LogK : Rat) < (0 : Rat) := by simpa only [hBridge61, hBridge1] using N3.lt hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((1427052406841 : Int) * 137438953472 - (178381550855 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 137438953472 := rfl
  have hBridge70 : (q11EdgeS003G036082E2LogUp - q11EdgeS003G036082E2LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1427052406840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (178381550855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 137438953472 * (1427052406840 : Int) = (1 : Int) * 1099511627776 * (178381550855 : Int) := rfl
  have hBridge76 : ((q11EdgeS003G036082E2LogUp - q11EdgeS003G036082E2LogDown) / q11EdgeS003G036082E2LogDown) = N3.frac (1) (1427052406840) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (1200340001887367352026095298746309676416012109641100252501164502814481376860083858086374282212401430465678356714238588786877240855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (152873891341232378769548466582347087787680589015581662084004689111181683222356872275977624652524577629477241121745497363311955733352089886807304437760 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (11771289633274893165255231926840725759651405354199787980468361061560989608121479165250277098244392477469747566374403296975020591468110921284162441707520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((312982601620940224288671149869039262602997891522082543586177594896637045949562757092275553054331030706684574514903181354625655848 : Int) * 152873891341232378769548466582347087787680589015581662084004689111181683222356872275977624652524577629477241121745497363311955733352089886807304437760 - (908406177308852257482390881994538261876632260374922911461465008158514352481601044073421427714282058971671713851038678092556964028230732263 : Int) * 1200340001887367352026095298746309676416012109641100252501164502814481376860083858086374282212401430465678356714238588786877240855) * (11771289633274893165255231926840725759651405354199787980468361061560989608121479165250277098244392477469747566374403296975020591468110921284162441707520 : Int) = (3069304403734870118369075268096349865524050927014874472581328319985013401176055214981726463119542308871985347010150963924061136050295628557255777191301 : Int) * 1200340001887367352026095298746309676416012109641100252501164502814481376860083858086374282212401430465678356714238588786877240855 * 152873891341232378769548466582347087787680589015581662084004689111181683222356872275977624652524577629477241121745497363311955733352089886807304437760 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS003G036082E2LogY * q11EdgeS003G036082E2LogH0)) - ((2 : Rat) * ((q11EdgeS003G036082E2LogY * q11EdgeS003G036082E2LogP6) / ((1 : Rat) - (q11EdgeS003G036082E2LogY ^ 2))))) = N3.frac (3069304403734870118369075268096349865524050927014874472581328319985013401176055214981726463119542308871985347010150963924061136050295628557255777191301) (11771289633274893165255231926840725759651405354199787980468361061560989608121479165250277098244392477469747566374403296975020591468110921284162441707520) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (-2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (-346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS003G036082E2LogK : Rat) * L2.hi) = N3.frac (-346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (11771289633274893165255231926840725759651405354199787980468361061560989608121479165250277098244392477469747566374403296975020591468110921284162441707520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1122597659423341099286578362163612915005817923946360395476184946209048233806751171612765989136161086794829136502685861299039897105036823395172352000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((3069304403734870118369075268096349865524050927014874472581328319985013401176055214981726463119542308871985347010150963924061136050295628557255777191301 : Int) * 250000000000000000000 + (-346573590279972654709 : Int) * 11771289633274893165255231926840725759651405354199787980468361061560989608121479165250277098244392477469747566374403296975020591468110921284162441707520) * (1122597659423341099286578362163612915005817923946360395476184946209048233806751171612765989136161086794829136502685861299039897105036823395172352000000000000000000000 : Int) = (-1263539127157510703862458450004038750631692212197253461808169852364283260243566903215214643521274415077604659618269802533488317862072482918400578924987173675249419147 : Int) * 11771289633274893165255231926840725759651405354199787980468361061560989608121479165250277098244392477469747566374403296975020591468110921284162441707520 * 250000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS003G036082E2LogY * q11EdgeS003G036082E2LogH0)) - ((2 : Rat) * ((q11EdgeS003G036082E2LogY * q11EdgeS003G036082E2LogP6) / ((1 : Rat) - (q11EdgeS003G036082E2LogY ^ 2))))) + ((q11EdgeS003G036082E2LogK : Rat) * L2.hi)) = N3.frac (-1263539127157510703862458450004038750631692212197253461808169852364283260243566903215214643521274415077604659618269802533488317862072482918400578924987173675249419147) (1122597659423341099286578362163612915005817923946360395476184946209048233806751171612765989136161086794829136502685861299039897105036823395172352000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (1200340001887367352026095298746309676416012109641100252501164502814481376860083858086374282212401430465678356714238588786877240855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (152873891341232378769548466582347087787680589015581662084004689111181683222356872275977624652524577629477241121745497363311955733352089886807304437760 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (11771289633274893165255231926840725759651405354199787980468361061560989608121479165250277098244392477469747566374403296975020591468110921284162441707520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((312982601620940224288671149869039262602997891522082543586177594896637045949562757092275553054331030706684574514903181354625655848 : Int) * 152873891341232378769548466582347087787680589015581662084004689111181683222356872275977624652524577629477241121745497363311955733352089886807304437760 + (908406177308852257482390881994538261876632260374922911461465008158514352481601044073421427714282058971671713851038678092556964028230732263 : Int) * 1200340001887367352026095298746309676416012109641100252501164502814481376860083858086374282212401430465678356714238588786877240855) * (11771289633274893165255231926840725759651405354199787980468361061560989608121479165250277098244392477469747566374403296975020591468110921284162441707520 : Int) = (3069304403874764669674638515748638061351209819343875840679066448350079012432466425263893023906849208739984784091788407857121092476549401017603309959803 : Int) * 1200340001887367352026095298746309676416012109641100252501164502814481376860083858086374282212401430465678356714238588786877240855 * 152873891341232378769548466582347087787680589015581662084004689111181683222356872275977624652524577629477241121745497363311955733352089886807304437760 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS003G036082E2LogY * q11EdgeS003G036082E2LogH0)) + ((2 : Rat) * ((q11EdgeS003G036082E2LogY * q11EdgeS003G036082E2LogP6) / ((1 : Rat) - (q11EdgeS003G036082E2LogY ^ 2))))) = N3.frac (3069304403874764669674638515748638061351209819343875840679066448350079012432466425263893023906849208739984784091788407857121092476549401017603309959803) (11771289633274893165255231926840725759651405354199787980468361061560989608121479165250277098244392477469747566374403296975020591468110921284162441707520) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (11771289633274893165255231926840725759651405354199787980468361061560989608121479165250277098244392477469747566374403296975020591468110921284162441707520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1427052406840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (11771289633274893165255231926840725759651405354199787980468361061560989608121479165250277098244392477469747566374403296975020591468110921284162441707520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((3069304403874764669674638515748638061351209819343875840679066448350079012432466425263893023906849208739984784091788407857121092476549401017603309959803 : Int) * 1427052406840 + (1 : Int) * 11771289633274893165255231926840725759651405354199787980468361061560989608121479165250277098244392477469747566374403296975020591468110921284162441707520) * (11771289633274893165255231926840725759651405354199787980468361061560989608121479165250277098244392477469747566374403296975020591468110921284162441707520 : Int) = (3069304403883013343358137429432622379185921419121308023881704035361198762418873301213997202048126781036493165962946338405189375286758729119105614084731 : Int) * 11771289633274893165255231926840725759651405354199787980468361061560989608121479165250277098244392477469747566374403296975020591468110921284162441707520 * 1427052406840 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS003G036082E2LogY * q11EdgeS003G036082E2LogH0)) + ((2 : Rat) * ((q11EdgeS003G036082E2LogY * q11EdgeS003G036082E2LogP6) / ((1 : Rat) - (q11EdgeS003G036082E2LogY ^ 2))))) + ((q11EdgeS003G036082E2LogUp - q11EdgeS003G036082E2LogDown) / q11EdgeS003G036082E2LogDown)) = N3.frac (3069304403883013343358137429432622379185921419121308023881704035361198762418873301213997202048126781036493165962946338405189375286758729119105614084731) (11771289633274893165255231926840725759651405354199787980468361061560989608121479165250277098244392477469747566374403296975020591468110921284162441707520) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (-2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (-693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS003G036082E2LogK : Rat) * L2.lo) = N3.frac (-693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (11771289633274893165255231926840725759651405354199787980468361061560989608121479165250277098244392477469747566374403296975020591468110921284162441707520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1122597659423341099286578362163612915005817923946360395476184946209048233806751171612765989136161086794829136502685861299039897105036823395172352000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((3069304403883013343358137429432622379185921419121308023881704035361198762418873301213997202048126781036493165962946338405189375286758729119105614084731 : Int) * 500000000000000000000 + (-693147180559945309417 : Int) * 11771289633274893165255231926840725759651405354199787980468361061560989608121479165250277098244392477469747566374403296975020591468110921284162441707520) * (1122597659423341099286578362163612915005817923946360395476184946209048233806751171612765989136161086794829136502685861299039897105036823395172352000000000000000000000 : Int) = (-1263539127143382664978047139750626284583224484921394105612750681404373350308211258192308080893021677031434580086668453710315964654559445508065049781046608390275480693 : Int) * 11771289633274893165255231926840725759651405354199787980468361061560989608121479165250277098244392477469747566374403296975020591468110921284162441707520 * 500000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS003G036082E2LogY * q11EdgeS003G036082E2LogH0)) + ((2 : Rat) * ((q11EdgeS003G036082E2LogY * q11EdgeS003G036082E2LogP6) / ((1 : Rat) - (q11EdgeS003G036082E2LogY ^ 2))))) + ((q11EdgeS003G036082E2LogUp - q11EdgeS003G036082E2LogDown) / q11EdgeS003G036082E2LogDown)) + ((q11EdgeS003G036082E2LogK : Rat) * L2.lo)) = N3.frac (-1263539127143382664978047139750626284583224484921394105612750681404373350308211258192308080893021677031434580086668453710315964654559445508065049781046608390275480693) (1122597659423341099286578362163612915005817923946360395476184946209048233806751171612765989136161086794829136502685861299039897105036823395172352000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (1122597659423341099286578362163612915005817923946360395476184946209048233806751171612765989136161086794829136502685861299039897105036823395172352000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (-1237554657983 : Int) * 1122597659423341099286578362163612915005817923946360395476184946209048233806751171612765989136161086794829136502685861299039897105036823395172352000000000000000000000 ≤ (-1263539127157510703862458450004038750631692212197253461808169852364283260243566903215214643521274415077604659618269802533488317862072482918400578924987173675249419147 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 548369186793549508611728436393396838184589472034798898849249814711692315101051454708522778008973057618376468481266824087945856924717416464278488404894750883528572928 rfl
  have hInt114 : (-1263539127157510703862458450004038750631692212197253461808169852364283260243566903215214643521274415077604659618269802533488317862072482918400578924987173675249419147 : Int) * 1099511627776 < ((-1237554657983 : Int)+1) * 1122597659423341099286578362163612915005817923946360395476184946209048233806751171612765989136161086794829136502685861299039897105036823395172352000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 574228472629791590674849925770216076821228451911561496626935131497355918705699716904243211127188029176452668021419037211094040180319406930893863595105249116471427071 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS003G036082E2LogY * q11EdgeS003G036082E2LogH0)) - ((2 : Rat) * ((q11EdgeS003G036082E2LogY * q11EdgeS003G036082E2LogP6) / ((1 : Rat) - (q11EdgeS003G036082E2LogY ^ 2))))) + ((q11EdgeS003G036082E2LogK : Rat) * L2.hi))) = N3.frac (-1237554657983) 1099511627776 := root129_rdn_cert (-1237554657983 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (1122597659423341099286578362163612915005817923946360395476184946209048233806751171612765989136161086794829136502685861299039897105036823395172352000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((-1237554657968 : Int)-1) * 1122597659423341099286578362163612915005817923946360395476184946209048233806751171612765989136161086794829136502685861299039897105036823395172352000000000000000000000 < (-1263539127143382664978047139750626284583224484921394105612750681404373350308211258192308080893021677031434580086668453710315964654559445508065049781046608390275480693 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 365944985948476966834130969783901355786493456450476378949634079121457234412962534272855705976107830829147233927080829294461773234203184312244303884187134178709471231 rfl
  have hInt118 : (-1263539127143382664978047139750626284583224484921394105612750681404373350308211258192308080893021677031434580086668453710315964654559445508065049781046608390275480693 : Int) * 1099511627776 ≤ (-1237554657968 : Int) * 1122597659423341099286578362163612915005817923946360395476184946209048233806751171612765989136161086794829136502685861299039897105036823395172352000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 756652673474864132452447392379711559219324467495884016526550867087590999393788637339910283160053255965681902575605032004578123870833639082928048115812865821290528768 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS003G036082E2LogY * q11EdgeS003G036082E2LogH0)) + ((2 : Rat) * ((q11EdgeS003G036082E2LogY * q11EdgeS003G036082E2LogP6) / ((1 : Rat) - (q11EdgeS003G036082E2LogY ^ 2))))) + ((q11EdgeS003G036082E2LogUp - q11EdgeS003G036082E2LogDown) / q11EdgeS003G036082E2LogDown)) + ((q11EdgeS003G036082E2LogK : Rat) * L2.lo))) = N3.frac (-1237554657968) 1099511627776 := root129_rup_cert (-1237554657968 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS003G036082E2LogPositive.lo = N3.frac (-1237554657983) (1099511627776) := rfl
  have hBridge121 : q11EdgeS003G036082E2LogPositive.hi = N3.frac (-77347166123) (68719476736) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (-1237554657983 : Int) * 1099511627776 = (-1237554657983 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS003G036082E2LogY * q11EdgeS003G036082E2LogH0)) - ((2 : Rat) * ((q11EdgeS003G036082E2LogY * q11EdgeS003G036082E2LogP6) / ((1 : Rat) - (q11EdgeS003G036082E2LogY ^ 2))))) + ((q11EdgeS003G036082E2LogK : Rat) * L2.hi))) = q11EdgeS003G036082E2LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (-1237554657968 : Int) * 68719476736 = (-77347166123 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS003G036082E2LogY * q11EdgeS003G036082E2LogH0)) + ((2 : Rat) * ((q11EdgeS003G036082E2LogY * q11EdgeS003G036082E2LogP6) / ((1 : Rat) - (q11EdgeS003G036082E2LogY ^ 2))))) + ((q11EdgeS003G036082E2LogUp - q11EdgeS003G036082E2LogDown) / q11EdgeS003G036082E2LogDown)) + ((q11EdgeS003G036082E2LogK : Rat) * L2.lo))) = q11EdgeS003G036082E2LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_neg (not_le_of_gt hBridge65), abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS003G036082E2LogValue : QI := ⟨((-1237554657983 : Rat) / 1099511627776), ((-77347166123 : Rat) / 68719476736)⟩
theorem q11EdgeS003G036082E2LogValue_exact : logI q11EdgeS003G036082E2LogArgument = q11EdgeS003G036082E2LogValue := by
  refine q11LogI082_exact q11EdgeS003G036082E2LogArgument q11EdgeS003G036082E2LogK q11EdgeS003G036082E2LogPositive q11EdgeS003G036082E2LogValue q11EdgeS003G036082E2LogK_exact q11EdgeS003G036082E2LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G036082E2LogArgument = N3.frac (2191273290503955829806631393285097315201) (6753306188322459053755329023280025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (6753306188322459053755329023280025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6753306188322459053755329023280024999999 rfl
  have hInt7 : (0 : Int) * 6753306188322459053755329023280025000000 < (2191273290503955829806631393285097315201 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2191273290503955829806631393285097315200 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G036082E2LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G036082E2LogPositive.lo = N3.frac (-1237554657983) (1099511627776) := rfl
  have hBridge10 : q11EdgeS003G036082E2LogPositive.hi = N3.frac (-77347166123) (68719476736) := rfl
  have hBridge11 : q11EdgeS003G036082E2LogValue.lo = N3.frac (-1237554657983) (1099511627776) := rfl
  have hBridge12 : q11EdgeS003G036082E2LogValue.hi = N3.frac (-77347166123) (68719476736) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (-1237554657983 : Int) * 1099511627776 = (-1237554657983 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS003G036082E2LogPositive.lo = q11EdgeS003G036082E2LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (-77347166123 : Int) * 68719476736 = (-77347166123 : Int) * 68719476736 := rfl
  have hBridge20 : q11EdgeS003G036082E2LogPositive.hi = q11EdgeS003G036082E2LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G036082E2AtanMagnitude : Rat := ((23034160034158003649 : Rat) / 40751696431250000000)
def q11EdgeS003G036082E2AtanReduced : Rat := ((23034160034158003649 : Rat) / 40751696431250000000)
def q11EdgeS003G036082E2AtanRatio : Rat := ((5316623637066007298 : Rat) / 104537552896658003649)
def q11EdgeS003G036082E2AtanDown : Rat := ((13979879353 : Rat) / 274877906944)
def q11EdgeS003G036082E2AtanUp : Rat := ((55919517413 : Rat) / 1099511627776)
def q11EdgeS003G036082E2AtanIndex : Nat := 2
theorem q11EdgeS003G036082E2AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G036082E2AtanArgument = q11EdgeS003G036082E2AtanMagnitude := by
  have hBridge1 : q11EdgeS003G036082E2AtanArgument = N3.frac (23034160034158003649) (40751696431250000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (40751696431250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 40751696431249999999 rfl
  have hInt5 : (0 : Int) * 40751696431250000000 ≤ (23034160034158003649 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 23034160034158003649 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G036082E2AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G036082E2AtanMagnitude = N3.frac (23034160034158003649) (40751696431250000000) := rfl
  have hInt8 : (40751696431250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (40751696431250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (23034160034158003649 : Int) * 40751696431250000000 = (23034160034158003649 : Int) * 40751696431250000000 := rfl
  have hBridge11 : q11EdgeS003G036082E2AtanArgument = q11EdgeS003G036082E2AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G036082E2AtanReduced_exact : q11AtanPArg082 q11EdgeS003G036082E2AtanMagnitude = q11EdgeS003G036082E2AtanReduced := by
  have hBridge1 : q11EdgeS003G036082E2AtanMagnitude = N3.frac (23034160034158003649) (40751696431250000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (40751696431250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 40751696431249999999 rfl
  have hInt4 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt5 : (23034160034158003649 : Int) * 1 ≤ (1 : Int) * 40751696431250000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 17717536397091996351 rfl
  have hBridge6 : q11EdgeS003G036082E2AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge1, hBridge2] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G036082E2AtanReduced = N3.frac (23034160034158003649) (40751696431250000000) := rfl
  have hInt8 : (40751696431250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (40751696431250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (23034160034158003649 : Int) * 40751696431250000000 = (23034160034158003649 : Int) * 40751696431250000000 := rfl
  have hBridge11 : q11EdgeS003G036082E2AtanMagnitude = q11EdgeS003G036082E2AtanReduced := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanPArg082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G036082E2AtanIndex_exact : atIdx q11EdgeS003G036082E2AtanReduced = q11EdgeS003G036082E2AtanIndex := by
  have hBridge1 : q11EdgeS003G036082E2AtanReduced = N3.frac (23034160034158003649) (40751696431250000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (40751696431250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 40751696431249999999 rfl
  have hInt12 : (1 : Int) * 40751696431250000000 ≤ (23034160034158003649 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 143521583842014029192 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS003G036082E2AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt23 : 0 < (40751696431250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 40751696431249999999 rfl
  have hInt24 : (3 : Int) * 40751696431250000000 ≤ (23034160034158003649 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 62018190979514029192 rfl
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS003G036082E2AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := rfl
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (40751696431250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 40751696431249999999 rfl
  have hInt35 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt36 : (23034160034158003649 : Int) * 8 < (5 : Int) * 40751696431250000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 19485201882985970807 rfl
  have hBridge37 : q11EdgeS003G036082E2AtanReduced < ((5 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge33] using N3.lt hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_pos hBridge37, q11EdgeS003G036082E2AtanIndex]
theorem q11EdgeS003G036082E2AtanRatio_exact : (q11EdgeS003G036082E2AtanReduced - (q11EdgeS003G036082E2AtanIndex : Rat) / 4) / (1 + q11EdgeS003G036082E2AtanReduced * ((q11EdgeS003G036082E2AtanIndex : Rat) / 4)) = q11EdgeS003G036082E2AtanRatio := by
  have hBridge1 : q11EdgeS003G036082E2AtanReduced = N3.frac (23034160034158003649) (40751696431250000000) := rfl
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge3 : (q11EdgeS003G036082E2AtanIndex : Rat) = (2 : Rat) := by simp only [q11EdgeS003G036082E2AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS003G036082E2AtanIndex : Rat) = N3.frac (2) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2 : Int) * 1 * (2 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G036082E2AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (2) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (40751696431250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (40751696431250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((23034160034158003649 : Int) * 2 - (1 : Int) * 40751696431250000000) * (40751696431250000000 : Int) = (2658311818533003649 : Int) * 40751696431250000000 * 2 := rfl
  have hBridge16 : (q11EdgeS003G036082E2AtanReduced - ((q11EdgeS003G036082E2AtanIndex : Rat) / (4 : Rat))) = N3.frac (2658311818533003649) (40751696431250000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (40751696431250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (81503392862500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (23034160034158003649 : Int) * (1 : Int) * (81503392862500000000 : Int) = (23034160034158003649 : Int) * 40751696431250000000 * 2 := rfl
  have hBridge22 : (q11EdgeS003G036082E2AtanReduced * ((q11EdgeS003G036082E2AtanIndex : Rat) / (4 : Rat))) = N3.frac (23034160034158003649) (81503392862500000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (81503392862500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (81503392862500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 81503392862500000000 + (23034160034158003649 : Int) * 1) * (81503392862500000000 : Int) = (104537552896658003649 : Int) * 1 * 81503392862500000000 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G036082E2AtanReduced * ((q11EdgeS003G036082E2AtanIndex : Rat) / (4 : Rat)))) = N3.frac (104537552896658003649) (81503392862500000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (40751696431250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (81503392862500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (104537552896658003649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (104537552896658003649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (2658311818533003649 : Int) * 81503392862500000000 * (104537552896658003649 : Int) = (5316623637066007298 : Int) * 40751696431250000000 * (104537552896658003649 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G036082E2AtanReduced - ((q11EdgeS003G036082E2AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G036082E2AtanReduced * ((q11EdgeS003G036082E2AtanIndex : Rat) / (4 : Rat))))) = N3.frac (5316623637066007298) (104537552896658003649) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G036082E2AtanRatio = N3.frac (5316623637066007298) (104537552896658003649) := rfl
  have hInt35 : (104537552896658003649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (104537552896658003649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (5316623637066007298 : Int) * 104537552896658003649 = (5316623637066007298 : Int) * 104537552896658003649 := rfl
  have hBridge38 : ((q11EdgeS003G036082E2AtanReduced - ((q11EdgeS003G036082E2AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G036082E2AtanReduced * ((q11EdgeS003G036082E2AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G036082E2AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G036082E2AtanDown_exact : rdn q11EdgeS003G036082E2AtanRatio = q11EdgeS003G036082E2AtanDown := by
  have hBridge1 : q11EdgeS003G036082E2AtanRatio = N3.frac (5316623637066007298) (104537552896658003649) := rfl
  have hInt2 : 0 < (104537552896658003649 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (55919517412 : Int) * 104537552896658003649 ≤ (5316623637066007298 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 50264861321660472860 rfl
  have hInt4 : (5316623637066007298 : Int) * 1099511627776 < ((55919517412 : Int)+1) * 104537552896658003649 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 54272691574997530788 rfl
  have hBridge5 : (rdn q11EdgeS003G036082E2AtanRatio) = N3.frac (55919517412) 1099511627776 := root129_rdn_cert (55919517412 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G036082E2AtanDown = N3.frac (13979879353) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (55919517412 : Int) * 274877906944 = (13979879353 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G036082E2AtanRatio) = q11EdgeS003G036082E2AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G036082E2AtanUp_exact : rup q11EdgeS003G036082E2AtanRatio = q11EdgeS003G036082E2AtanUp := by
  have hBridge1 : q11EdgeS003G036082E2AtanRatio = N3.frac (5316623637066007298) (104537552896658003649) := rfl
  have hInt2 : 0 < (104537552896658003649 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((55919517413 : Int)-1) * 104537552896658003649 < (5316623637066007298 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 50264861321660472859 rfl
  have hInt4 : (5316623637066007298 : Int) * 1099511627776 ≤ (55919517413 : Int) * 104537552896658003649 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 54272691574997530789 rfl
  have hBridge5 : (rup q11EdgeS003G036082E2AtanRatio) = N3.frac (55919517413) 1099511627776 := root129_rup_cert (55919517413 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G036082E2AtanUp = N3.frac (55919517413) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (55919517413 : Int) * 1099511627776 = (55919517413 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G036082E2AtanRatio) = q11EdgeS003G036082E2AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G036082E2AtanH0 : Rat := ((775059204480181352181721213099221038268317650994461344404277159435443388768469975775367118105726451285253067113149183 : Rat) / (315 * 2 ^ 380))
def q11EdgeS003G036082E2AtanH1 : Rat := ((3416919109583764991289991558133496590679617965913112655128990991359892736222289626648073544273 : Rat) / (315 * 2 ^ 304))
def q11EdgeS003G036082E2AtanH2 : Rat := ((27125518367849804427809210924109808464218094832527941920194646704246623 : Rat) / (315 * 2 ^ 228))
def q11EdgeS003G036082E2AtanH3 : Rat := ((51277768064586959648315221371293895035363305469 : Rat) / (63 * 2 ^ 152))
def q11EdgeS003G036082E2AtanH4 : Rat := ((75397960704048876029365 : Rat) / (9 * 2 ^ 76))
def q11EdgeS003G036082E2AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G036082E2AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G036082E2AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G036082E2AtanP1 : Rat := ((195437026724435698609 : Rat) / (1 * 2 ^ 76))
def q11EdgeS003G036082E2AtanP2 : Rat := ((38195631414887793453557675087109884534881 : Rat) / (1 * 2 ^ 152))
def q11EdgeS003G036082E2AtanP3 : Rat := ((7464840637588121404121686912373597916904820037681842263680529 : Rat) / (1 * 2 ^ 228))
def q11EdgeS003G036082E2AtanP4 : Rat := ((1458906259181963302444490346452218848212612726569557621172297507030300013705684161 : Rat) / (1 * 2 ^ 304))
def q11EdgeS003G036082E2AtanP5 : Rat := ((285124301564191875746418129254906424370888052913566955155130229687249440629482631080884766088341032049 : Rat) / (1 * 2 ^ 380))
def q11EdgeS003G036082E2AtanP6 : Rat := ((55723845744587030883300022298941048283541278220404670701565655784676682710646833439167002702323196884460134036257373719841 : Rat) / (1 * 2 ^ 456))
theorem q11EdgeS003G036082E2AtanH6_exact : hsum (-q11EdgeS003G036082E2AtanDown ^ 2) 6 0 = q11EdgeS003G036082E2AtanH6 := by
  have hBridge1 : q11EdgeS003G036082E2AtanDown = N3.frac (13979879353) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (13979879353 : Int) * (13979879353 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (195437026724435698609 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS003G036082E2AtanDown * q11EdgeS003G036082E2AtanDown) = N3.frac (195437026724435698609) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G036082E2AtanDown ^ 2) = (q11EdgeS003G036082E2AtanDown * q11EdgeS003G036082E2AtanDown) := pow_two q11EdgeS003G036082E2AtanDown
  have hBridge8 : (q11EdgeS003G036082E2AtanDown ^ 2) = N3.frac (195437026724435698609) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G036082E2AtanDown ^ 2)) = N3.frac (-195437026724435698609) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (195437026724435698609) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G036082E2AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G036082E2AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G036082E2AtanH5_exact : hsum (-q11EdgeS003G036082E2AtanDown ^ 2) 5 1 = q11EdgeS003G036082E2AtanH5 := by
  have hBridge1 : q11EdgeS003G036082E2AtanDown = N3.frac (13979879353) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (13979879353 : Int) * (13979879353 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (195437026724435698609 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS003G036082E2AtanDown * q11EdgeS003G036082E2AtanDown) = N3.frac (195437026724435698609) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G036082E2AtanDown ^ 2) = (q11EdgeS003G036082E2AtanDown * q11EdgeS003G036082E2AtanDown) := pow_two q11EdgeS003G036082E2AtanDown
  have hBridge8 : (q11EdgeS003G036082E2AtanDown ^ 2) = N3.frac (195437026724435698609) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G036082E2AtanDown ^ 2)) = N3.frac (-195437026724435698609) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (195437026724435698609) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G036082E2AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G036082E2AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-195437026724435698609 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G036082E2AtanDown ^ 2)) * q11EdgeS003G036082E2AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G036082E2AtanDown ^ 2)) * q11EdgeS003G036082E2AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G036082E2AtanDown ^ 2)) * q11EdgeS003G036082E2AtanH6)) = q11EdgeS003G036082E2AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G036082E2AtanDown ^ 2) 5 0 q11EdgeS003G036082E2AtanH6 q11EdgeS003G036082E2AtanH5 q11EdgeS003G036082E2AtanH6_exact hBridge33
private theorem root158SharedFracBridge_7a3c596d7c615086 : q11EdgeS003G036082E2AtanH4 = N3.frac (75397960704048876029365) (((9 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS003G036082E2AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G036082E2AtanH4_exact : hsum (-q11EdgeS003G036082E2AtanDown ^ 2) 4 2 = q11EdgeS003G036082E2AtanH4 := by
  have hBridge1 : q11EdgeS003G036082E2AtanDown = N3.frac (13979879353) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (13979879353 : Int) * (13979879353 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (195437026724435698609 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS003G036082E2AtanDown * q11EdgeS003G036082E2AtanDown) = N3.frac (195437026724435698609) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G036082E2AtanDown ^ 2) = (q11EdgeS003G036082E2AtanDown * q11EdgeS003G036082E2AtanDown) := pow_two q11EdgeS003G036082E2AtanDown
  have hBridge8 : (q11EdgeS003G036082E2AtanDown ^ 2) = N3.frac (195437026724435698609) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G036082E2AtanDown ^ 2)) = N3.frac (-195437026724435698609) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (195437026724435698609) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G036082E2AtanH4 = N3.frac (75397960704048876029365) (((9 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_7a3c596d7c615086
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G036082E2AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt23 : (-195437026724435698609 : Int) * (1 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (-17767002429494154419 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G036082E2AtanDown ^ 2)) * q11EdgeS003G036082E2AtanH5) = N3.frac (-17767002429494154419) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt27 : (((9 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt28 : ((1 : Int) * ((1 * 2 ^ 76 : Nat) : Int) + (-17767002429494154419 : Int) * 9) * (((9 * 2 ^ 76 : Nat) : Int) : Int) = (75397960704048876029365 : Int) * 9 * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G036082E2AtanDown ^ 2)) * q11EdgeS003G036082E2AtanH5)) = N3.frac (75397960704048876029365) (((9 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((9 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt31 : (((9 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt32 : (75397960704048876029365 : Int) * ((9 * 2 ^ 76 : Nat) : Int) = (75397960704048876029365 : Int) * ((9 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G036082E2AtanDown ^ 2)) * q11EdgeS003G036082E2AtanH5)) = q11EdgeS003G036082E2AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G036082E2AtanDown ^ 2) 4 1 q11EdgeS003G036082E2AtanH5 q11EdgeS003G036082E2AtanH4 q11EdgeS003G036082E2AtanH5_exact hBridge33
private theorem root158SharedFracBridge_6bced5a948f6d897 : q11EdgeS003G036082E2AtanH3 = N3.frac (51277768064586959648315221371293895035363305469) (((63 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS003G036082E2AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G036082E2AtanH3_exact : hsum (-q11EdgeS003G036082E2AtanDown ^ 2) 3 3 = q11EdgeS003G036082E2AtanH3 := by
  have hBridge1 : q11EdgeS003G036082E2AtanDown = N3.frac (13979879353) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (13979879353 : Int) * (13979879353 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (195437026724435698609 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS003G036082E2AtanDown * q11EdgeS003G036082E2AtanDown) = N3.frac (195437026724435698609) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G036082E2AtanDown ^ 2) = (q11EdgeS003G036082E2AtanDown * q11EdgeS003G036082E2AtanDown) := pow_two q11EdgeS003G036082E2AtanDown
  have hBridge8 : (q11EdgeS003G036082E2AtanDown ^ 2) = N3.frac (195437026724435698609) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G036082E2AtanDown ^ 2)) = N3.frac (-195437026724435698609) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (195437026724435698609) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G036082E2AtanH3 = N3.frac (51277768064586959648315221371293895035363305469) (((63 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_6bced5a948f6d897
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G036082E2AtanH4 = N3.frac (75397960704048876029365) (((9 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_7a3c596d7c615086
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((9 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt22 : (((9 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt23 : (-195437026724435698609 : Int) * (75397960704048876029365 : Int) * (((9 * 2 ^ 152 : Nat) : Int) : Int) = (-14735553261085152826153361269704267773653285 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((9 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G036082E2AtanDown ^ 2)) * q11EdgeS003G036082E2AtanH4) = N3.frac (-14735553261085152826153361269704267773653285) (((9 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((9 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt27 : (((63 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt28 : ((1 : Int) * ((9 * 2 ^ 152 : Nat) : Int) + (-14735553261085152826153361269704267773653285 : Int) * 7) * (((63 * 2 ^ 152 : Nat) : Int) : Int) = (51277768064586959648315221371293895035363305469 : Int) * 7 * ((9 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G036082E2AtanDown ^ 2)) * q11EdgeS003G036082E2AtanH4)) = N3.frac (51277768064586959648315221371293895035363305469) (((63 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((63 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt31 : (((63 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt32 : (51277768064586959648315221371293895035363305469 : Int) * ((63 * 2 ^ 152 : Nat) : Int) = (51277768064586959648315221371293895035363305469 : Int) * ((63 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G036082E2AtanDown ^ 2)) * q11EdgeS003G036082E2AtanH4)) = q11EdgeS003G036082E2AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G036082E2AtanDown ^ 2) 3 2 q11EdgeS003G036082E2AtanH4 q11EdgeS003G036082E2AtanH3 q11EdgeS003G036082E2AtanH4_exact hBridge33
private theorem root158SharedFracBridge_d5e2b60100d3746e : q11EdgeS003G036082E2AtanH2 = N3.frac (27125518367849804427809210924109808464218094832527941920194646704246623) (((315 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS003G036082E2AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G036082E2AtanH2_exact : hsum (-q11EdgeS003G036082E2AtanDown ^ 2) 2 4 = q11EdgeS003G036082E2AtanH2 := by
  have hBridge1 : q11EdgeS003G036082E2AtanDown = N3.frac (13979879353) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (13979879353 : Int) * (13979879353 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (195437026724435698609 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS003G036082E2AtanDown * q11EdgeS003G036082E2AtanDown) = N3.frac (195437026724435698609) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G036082E2AtanDown ^ 2) = (q11EdgeS003G036082E2AtanDown * q11EdgeS003G036082E2AtanDown) := pow_two q11EdgeS003G036082E2AtanDown
  have hBridge8 : (q11EdgeS003G036082E2AtanDown ^ 2) = N3.frac (195437026724435698609) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G036082E2AtanDown ^ 2)) = N3.frac (-195437026724435698609) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (195437026724435698609) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G036082E2AtanH2 = N3.frac (27125518367849804427809210924109808464218094832527941920194646704246623) (((315 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_d5e2b60100d3746e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G036082E2AtanH3 = N3.frac (51277768064586959648315221371293895035363305469) (((63 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_6bced5a948f6d897
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((63 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt22 : (((63 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt23 : (-195437026724435698609 : Int) * (51277768064586959648315221371293895035363305469 : Int) * (((63 * 2 ^ 228 : Nat) : Int) : Int) = (-10021574527608097043028056721195850961629349078591028151558485392621 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((63 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G036082E2AtanDown ^ 2)) * q11EdgeS003G036082E2AtanH3) = N3.frac (-10021574527608097043028056721195850961629349078591028151558485392621) (((63 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((63 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt27 : (((315 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt28 : ((1 : Int) * ((63 * 2 ^ 228 : Nat) : Int) + (-10021574527608097043028056721195850961629349078591028151558485392621 : Int) * 5) * (((315 * 2 ^ 228 : Nat) : Int) : Int) = (27125518367849804427809210924109808464218094832527941920194646704246623 : Int) * 5 * ((63 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G036082E2AtanDown ^ 2)) * q11EdgeS003G036082E2AtanH3)) = N3.frac (27125518367849804427809210924109808464218094832527941920194646704246623) (((315 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((315 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt31 : (((315 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt32 : (27125518367849804427809210924109808464218094832527941920194646704246623 : Int) * ((315 * 2 ^ 228 : Nat) : Int) = (27125518367849804427809210924109808464218094832527941920194646704246623 : Int) * ((315 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G036082E2AtanDown ^ 2)) * q11EdgeS003G036082E2AtanH3)) = q11EdgeS003G036082E2AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G036082E2AtanDown ^ 2) 2 3 q11EdgeS003G036082E2AtanH3 q11EdgeS003G036082E2AtanH2 q11EdgeS003G036082E2AtanH3_exact hBridge33
private theorem root158SharedFracBridge_6d84aa7c6769d1d9 : q11EdgeS003G036082E2AtanH1 = N3.frac (3416919109583764991289991558133496590679617965913112655128990991359892736222289626648073544273) (((315 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS003G036082E2AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G036082E2AtanH1_exact : hsum (-q11EdgeS003G036082E2AtanDown ^ 2) 1 5 = q11EdgeS003G036082E2AtanH1 := by
  have hBridge1 : q11EdgeS003G036082E2AtanDown = N3.frac (13979879353) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (13979879353 : Int) * (13979879353 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (195437026724435698609 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS003G036082E2AtanDown * q11EdgeS003G036082E2AtanDown) = N3.frac (195437026724435698609) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G036082E2AtanDown ^ 2) = (q11EdgeS003G036082E2AtanDown * q11EdgeS003G036082E2AtanDown) := pow_two q11EdgeS003G036082E2AtanDown
  have hBridge8 : (q11EdgeS003G036082E2AtanDown ^ 2) = N3.frac (195437026724435698609) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G036082E2AtanDown ^ 2)) = N3.frac (-195437026724435698609) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (195437026724435698609) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G036082E2AtanH1 = N3.frac (3416919109583764991289991558133496590679617965913112655128990991359892736222289626648073544273) (((315 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_6d84aa7c6769d1d9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G036082E2AtanH2 = N3.frac (27125518367849804427809210924109808464218094832527941920194646704246623) (((315 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_d5e2b60100d3746e
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((315 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt22 : (((315 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt23 : (-195437026724435698609 : Int) * (27125518367849804427809210924109808464218094832527941920194646704246623 : Int) * (((315 * 2 ^ 304 : Nat) : Int) : Int) = (-5301330658171633640997198394258719886848935445660245939724963555467847380116039740034047407 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((315 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G036082E2AtanDown ^ 2)) * q11EdgeS003G036082E2AtanH2) = N3.frac (-5301330658171633640997198394258719886848935445660245939724963555467847380116039740034047407) (((315 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((315 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt27 : (((315 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt28 : ((1 : Int) * ((315 * 2 ^ 304 : Nat) : Int) + (-5301330658171633640997198394258719886848935445660245939724963555467847380116039740034047407 : Int) * 3) * (((315 * 2 ^ 304 : Nat) : Int) : Int) = (3416919109583764991289991558133496590679617965913112655128990991359892736222289626648073544273 : Int) * 3 * ((315 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G036082E2AtanDown ^ 2)) * q11EdgeS003G036082E2AtanH2)) = N3.frac (3416919109583764991289991558133496590679617965913112655128990991359892736222289626648073544273) (((315 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((315 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt31 : (((315 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt32 : (3416919109583764991289991558133496590679617965913112655128990991359892736222289626648073544273 : Int) * ((315 * 2 ^ 304 : Nat) : Int) = (3416919109583764991289991558133496590679617965913112655128990991359892736222289626648073544273 : Int) * ((315 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G036082E2AtanDown ^ 2)) * q11EdgeS003G036082E2AtanH2)) = q11EdgeS003G036082E2AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G036082E2AtanDown ^ 2) 1 4 q11EdgeS003G036082E2AtanH2 q11EdgeS003G036082E2AtanH1 q11EdgeS003G036082E2AtanH2_exact hBridge33
private theorem root158SharedFracBridge_fc7c2ff08bd7c1b7 : q11EdgeS003G036082E2AtanH0 = N3.frac (775059204480181352181721213099221038268317650994461344404277159435443388768469975775367118105726451285253067113149183) (((315 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS003G036082E2AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G036082E2AtanH0_exact : hsum (-q11EdgeS003G036082E2AtanDown ^ 2) 0 6 = q11EdgeS003G036082E2AtanH0 := by
  have hBridge1 : q11EdgeS003G036082E2AtanDown = N3.frac (13979879353) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (13979879353 : Int) * (13979879353 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (195437026724435698609 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS003G036082E2AtanDown * q11EdgeS003G036082E2AtanDown) = N3.frac (195437026724435698609) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G036082E2AtanDown ^ 2) = (q11EdgeS003G036082E2AtanDown * q11EdgeS003G036082E2AtanDown) := pow_two q11EdgeS003G036082E2AtanDown
  have hBridge8 : (q11EdgeS003G036082E2AtanDown ^ 2) = N3.frac (195437026724435698609) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G036082E2AtanDown ^ 2)) = N3.frac (-195437026724435698609) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (195437026724435698609) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G036082E2AtanH0 = N3.frac (775059204480181352181721213099221038268317650994461344404277159435443388768469975775367118105726451285253067113149183) (((315 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_fc7c2ff08bd7c1b7
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G036082E2AtanH1 = N3.frac (3416919109583764991289991558133496590679617965913112655128990991359892736222289626648073544273) (((315 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_6d84aa7c6769d1d9
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((315 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt22 : (((315 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt23 : (-195437026724435698609 : Int) * (3416919109583764991289991558133496590679617965913112655128990991359892736222289626648073544273 : Int) * (((315 * 2 ^ 380 : Nat) : Int) : Int) = (-667792511334957310022388872356358519189715892827136870954866960644258607881358136851248787320325393127421446016257 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((315 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G036082E2AtanDown ^ 2)) * q11EdgeS003G036082E2AtanH1) = N3.frac (-667792511334957310022388872356358519189715892827136870954866960644258607881358136851248787320325393127421446016257) (((315 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((315 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt27 : (((315 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt28 : ((1 : Int) * ((315 * 2 ^ 380 : Nat) : Int) + (-667792511334957310022388872356358519189715892827136870954866960644258607881358136851248787320325393127421446016257 : Int) * 1) * (((315 * 2 ^ 380 : Nat) : Int) : Int) = (775059204480181352181721213099221038268317650994461344404277159435443388768469975775367118105726451285253067113149183 : Int) * 1 * ((315 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G036082E2AtanDown ^ 2)) * q11EdgeS003G036082E2AtanH1)) = N3.frac (775059204480181352181721213099221038268317650994461344404277159435443388768469975775367118105726451285253067113149183) (((315 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((315 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt31 : (((315 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt32 : (775059204480181352181721213099221038268317650994461344404277159435443388768469975775367118105726451285253067113149183 : Int) * ((315 * 2 ^ 380 : Nat) : Int) = (775059204480181352181721213099221038268317650994461344404277159435443388768469975775367118105726451285253067113149183 : Int) * ((315 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G036082E2AtanDown ^ 2)) * q11EdgeS003G036082E2AtanH1)) = q11EdgeS003G036082E2AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G036082E2AtanDown ^ 2) 0 5 q11EdgeS003G036082E2AtanH1 q11EdgeS003G036082E2AtanH0 q11EdgeS003G036082E2AtanH1_exact hBridge33
theorem q11EdgeS003G036082E2AtanP0_exact : (q11EdgeS003G036082E2AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G036082E2AtanP0 := by
  have hBridge1 : q11EdgeS003G036082E2AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G036082E2AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_2e37ca21895c91e5 : q11EdgeS003G036082E2AtanP1 = N3.frac (195437026724435698609) (((1 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS003G036082E2AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G036082E2AtanP1_exact : (q11EdgeS003G036082E2AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G036082E2AtanP1 := by
  have hBridge1 : q11EdgeS003G036082E2AtanP1 = N3.frac (195437026724435698609) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_2e37ca21895c91e5
  have hBridge2 : q11EdgeS003G036082E2AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G036082E2AtanDown = N3.frac (13979879353) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (13979879353 : Int) * (13979879353 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (195437026724435698609 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS003G036082E2AtanDown * q11EdgeS003G036082E2AtanDown) = N3.frac (195437026724435698609) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G036082E2AtanDown ^ 2) = (q11EdgeS003G036082E2AtanDown * q11EdgeS003G036082E2AtanDown) := pow_two q11EdgeS003G036082E2AtanDown
  have hBridge10 : (q11EdgeS003G036082E2AtanDown ^ 2) = N3.frac (195437026724435698609) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (195437026724435698609 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (195437026724435698609 : Int) * 1 * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G036082E2AtanP0 * (q11EdgeS003G036082E2AtanDown ^ 2)) = N3.frac (195437026724435698609) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (195437026724435698609 : Int) * ((1 * 2 ^ 76 : Nat) : Int) = (195437026724435698609 : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G036082E2AtanP0 * (q11EdgeS003G036082E2AtanDown ^ 2)) = q11EdgeS003G036082E2AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G036082E2AtanDown ^ 2) 0 q11EdgeS003G036082E2AtanP0 q11EdgeS003G036082E2AtanP1 q11EdgeS003G036082E2AtanP0_exact hBridge19
private theorem root158SharedFracBridge_c6aa6458a9cf5555 : q11EdgeS003G036082E2AtanP2 = N3.frac (38195631414887793453557675087109884534881) (((1 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS003G036082E2AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G036082E2AtanP2_exact : (q11EdgeS003G036082E2AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G036082E2AtanP2 := by
  have hBridge1 : q11EdgeS003G036082E2AtanP2 = N3.frac (38195631414887793453557675087109884534881) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_c6aa6458a9cf5555
  have hBridge2 : q11EdgeS003G036082E2AtanP1 = N3.frac (195437026724435698609) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_2e37ca21895c91e5
  have hBridge3 : q11EdgeS003G036082E2AtanDown = N3.frac (13979879353) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (13979879353 : Int) * (13979879353 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (195437026724435698609 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS003G036082E2AtanDown * q11EdgeS003G036082E2AtanDown) = N3.frac (195437026724435698609) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G036082E2AtanDown ^ 2) = (q11EdgeS003G036082E2AtanDown * q11EdgeS003G036082E2AtanDown) := pow_two q11EdgeS003G036082E2AtanDown
  have hBridge10 : (q11EdgeS003G036082E2AtanDown ^ 2) = N3.frac (195437026724435698609) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (195437026724435698609 : Int) * (195437026724435698609 : Int) * (((1 * 2 ^ 152 : Nat) : Int) : Int) = (38195631414887793453557675087109884534881 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G036082E2AtanP1 * (q11EdgeS003G036082E2AtanDown ^ 2)) = N3.frac (38195631414887793453557675087109884534881) (((1 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (38195631414887793453557675087109884534881 : Int) * ((1 * 2 ^ 152 : Nat) : Int) = (38195631414887793453557675087109884534881 : Int) * ((1 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G036082E2AtanP1 * (q11EdgeS003G036082E2AtanDown ^ 2)) = q11EdgeS003G036082E2AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G036082E2AtanDown ^ 2) 1 q11EdgeS003G036082E2AtanP1 q11EdgeS003G036082E2AtanP2 q11EdgeS003G036082E2AtanP1_exact hBridge19
private theorem root158SharedFracBridge_ff06c7fd15387008 : q11EdgeS003G036082E2AtanP3 = N3.frac (7464840637588121404121686912373597916904820037681842263680529) (((1 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS003G036082E2AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G036082E2AtanP3_exact : (q11EdgeS003G036082E2AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G036082E2AtanP3 := by
  have hBridge1 : q11EdgeS003G036082E2AtanP3 = N3.frac (7464840637588121404121686912373597916904820037681842263680529) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_ff06c7fd15387008
  have hBridge2 : q11EdgeS003G036082E2AtanP2 = N3.frac (38195631414887793453557675087109884534881) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_c6aa6458a9cf5555
  have hBridge3 : q11EdgeS003G036082E2AtanDown = N3.frac (13979879353) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (13979879353 : Int) * (13979879353 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (195437026724435698609 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS003G036082E2AtanDown * q11EdgeS003G036082E2AtanDown) = N3.frac (195437026724435698609) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G036082E2AtanDown ^ 2) = (q11EdgeS003G036082E2AtanDown * q11EdgeS003G036082E2AtanDown) := pow_two q11EdgeS003G036082E2AtanDown
  have hBridge10 : (q11EdgeS003G036082E2AtanDown ^ 2) = N3.frac (195437026724435698609) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (38195631414887793453557675087109884534881 : Int) * (195437026724435698609 : Int) * (((1 * 2 ^ 228 : Nat) : Int) : Int) = (7464840637588121404121686912373597916904820037681842263680529 : Int) * ((1 * 2 ^ 152 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G036082E2AtanP2 * (q11EdgeS003G036082E2AtanDown ^ 2)) = N3.frac (7464840637588121404121686912373597916904820037681842263680529) (((1 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (7464840637588121404121686912373597916904820037681842263680529 : Int) * ((1 * 2 ^ 228 : Nat) : Int) = (7464840637588121404121686912373597916904820037681842263680529 : Int) * ((1 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G036082E2AtanP2 * (q11EdgeS003G036082E2AtanDown ^ 2)) = q11EdgeS003G036082E2AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G036082E2AtanDown ^ 2) 2 q11EdgeS003G036082E2AtanP2 q11EdgeS003G036082E2AtanP3 q11EdgeS003G036082E2AtanP2_exact hBridge19
private theorem root158SharedFracBridge_73e78356a8d64030 : q11EdgeS003G036082E2AtanP4 = N3.frac (1458906259181963302444490346452218848212612726569557621172297507030300013705684161) (((1 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS003G036082E2AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G036082E2AtanP4_exact : (q11EdgeS003G036082E2AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G036082E2AtanP4 := by
  have hBridge1 : q11EdgeS003G036082E2AtanP4 = N3.frac (1458906259181963302444490346452218848212612726569557621172297507030300013705684161) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_73e78356a8d64030
  have hBridge2 : q11EdgeS003G036082E2AtanP3 = N3.frac (7464840637588121404121686912373597916904820037681842263680529) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_ff06c7fd15387008
  have hBridge3 : q11EdgeS003G036082E2AtanDown = N3.frac (13979879353) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (13979879353 : Int) * (13979879353 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (195437026724435698609 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS003G036082E2AtanDown * q11EdgeS003G036082E2AtanDown) = N3.frac (195437026724435698609) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G036082E2AtanDown ^ 2) = (q11EdgeS003G036082E2AtanDown * q11EdgeS003G036082E2AtanDown) := pow_two q11EdgeS003G036082E2AtanDown
  have hBridge10 : (q11EdgeS003G036082E2AtanDown ^ 2) = N3.frac (195437026724435698609) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (7464840637588121404121686912373597916904820037681842263680529 : Int) * (195437026724435698609 : Int) * (((1 * 2 ^ 304 : Nat) : Int) : Int) = (1458906259181963302444490346452218848212612726569557621172297507030300013705684161 : Int) * ((1 * 2 ^ 228 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G036082E2AtanP3 * (q11EdgeS003G036082E2AtanDown ^ 2)) = N3.frac (1458906259181963302444490346452218848212612726569557621172297507030300013705684161) (((1 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1458906259181963302444490346452218848212612726569557621172297507030300013705684161 : Int) * ((1 * 2 ^ 304 : Nat) : Int) = (1458906259181963302444490346452218848212612726569557621172297507030300013705684161 : Int) * ((1 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G036082E2AtanP3 * (q11EdgeS003G036082E2AtanDown ^ 2)) = q11EdgeS003G036082E2AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G036082E2AtanDown ^ 2) 3 q11EdgeS003G036082E2AtanP3 q11EdgeS003G036082E2AtanP4 q11EdgeS003G036082E2AtanP3_exact hBridge19
private theorem root158SharedFracBridge_83450fb600eadfca : q11EdgeS003G036082E2AtanP5 = N3.frac (285124301564191875746418129254906424370888052913566955155130229687249440629482631080884766088341032049) (((1 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS003G036082E2AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G036082E2AtanP5_exact : (q11EdgeS003G036082E2AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G036082E2AtanP5 := by
  have hBridge1 : q11EdgeS003G036082E2AtanP5 = N3.frac (285124301564191875746418129254906424370888052913566955155130229687249440629482631080884766088341032049) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_83450fb600eadfca
  have hBridge2 : q11EdgeS003G036082E2AtanP4 = N3.frac (1458906259181963302444490346452218848212612726569557621172297507030300013705684161) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_73e78356a8d64030
  have hBridge3 : q11EdgeS003G036082E2AtanDown = N3.frac (13979879353) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (13979879353 : Int) * (13979879353 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (195437026724435698609 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS003G036082E2AtanDown * q11EdgeS003G036082E2AtanDown) = N3.frac (195437026724435698609) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G036082E2AtanDown ^ 2) = (q11EdgeS003G036082E2AtanDown * q11EdgeS003G036082E2AtanDown) := pow_two q11EdgeS003G036082E2AtanDown
  have hBridge10 : (q11EdgeS003G036082E2AtanDown ^ 2) = N3.frac (195437026724435698609) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1458906259181963302444490346452218848212612726569557621172297507030300013705684161 : Int) * (195437026724435698609 : Int) * (((1 * 2 ^ 380 : Nat) : Int) : Int) = (285124301564191875746418129254906424370888052913566955155130229687249440629482631080884766088341032049 : Int) * ((1 * 2 ^ 304 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G036082E2AtanP4 * (q11EdgeS003G036082E2AtanDown ^ 2)) = N3.frac (285124301564191875746418129254906424370888052913566955155130229687249440629482631080884766088341032049) (((1 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (285124301564191875746418129254906424370888052913566955155130229687249440629482631080884766088341032049 : Int) * ((1 * 2 ^ 380 : Nat) : Int) = (285124301564191875746418129254906424370888052913566955155130229687249440629482631080884766088341032049 : Int) * ((1 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G036082E2AtanP4 * (q11EdgeS003G036082E2AtanDown ^ 2)) = q11EdgeS003G036082E2AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G036082E2AtanDown ^ 2) 4 q11EdgeS003G036082E2AtanP4 q11EdgeS003G036082E2AtanP5 q11EdgeS003G036082E2AtanP4_exact hBridge19
private theorem root158SharedFracBridge_60b50bb67dc0d453 : q11EdgeS003G036082E2AtanP6 = N3.frac (55723845744587030883300022298941048283541278220404670701565655784676682710646833439167002702323196884460134036257373719841) (((1 * 2 ^ 456 : Nat) : Int)) := by simp only [q11EdgeS003G036082E2AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G036082E2AtanP6_exact : (q11EdgeS003G036082E2AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G036082E2AtanP6 := by
  have hBridge1 : q11EdgeS003G036082E2AtanP6 = N3.frac (55723845744587030883300022298941048283541278220404670701565655784676682710646833439167002702323196884460134036257373719841) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_60b50bb67dc0d453
  have hBridge2 : q11EdgeS003G036082E2AtanP5 = N3.frac (285124301564191875746418129254906424370888052913566955155130229687249440629482631080884766088341032049) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_83450fb600eadfca
  have hBridge3 : q11EdgeS003G036082E2AtanDown = N3.frac (13979879353) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (13979879353 : Int) * (13979879353 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (195437026724435698609 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS003G036082E2AtanDown * q11EdgeS003G036082E2AtanDown) = N3.frac (195437026724435698609) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G036082E2AtanDown ^ 2) = (q11EdgeS003G036082E2AtanDown * q11EdgeS003G036082E2AtanDown) := pow_two q11EdgeS003G036082E2AtanDown
  have hBridge10 : (q11EdgeS003G036082E2AtanDown ^ 2) = N3.frac (195437026724435698609) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (285124301564191875746418129254906424370888052913566955155130229687249440629482631080884766088341032049 : Int) * (195437026724435698609 : Int) * (((1 * 2 ^ 456 : Nat) : Int) : Int) = (55723845744587030883300022298941048283541278220404670701565655784676682710646833439167002702323196884460134036257373719841 : Int) * ((1 * 2 ^ 380 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G036082E2AtanP5 * (q11EdgeS003G036082E2AtanDown ^ 2)) = N3.frac (55723845744587030883300022298941048283541278220404670701565655784676682710646833439167002702323196884460134036257373719841) (((1 * 2 ^ 456 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (55723845744587030883300022298941048283541278220404670701565655784676682710646833439167002702323196884460134036257373719841 : Int) * ((1 * 2 ^ 456 : Nat) : Int) = (55723845744587030883300022298941048283541278220404670701565655784676682710646833439167002702323196884460134036257373719841 : Int) * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G036082E2AtanP5 * (q11EdgeS003G036082E2AtanDown ^ 2)) = q11EdgeS003G036082E2AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G036082E2AtanDown ^ 2) 5 q11EdgeS003G036082E2AtanP5 q11EdgeS003G036082E2AtanP6 q11EdgeS003G036082E2AtanP5_exact hBridge19
def q11EdgeS003G036082E2AtanSeries : QI := ⟨((10642932909181931983771718205957894480411725734815365596523277456908670311848922094239379252038715041433285966469924704625294510944130801672710828631037 : Rat) / (4095 * 2 ^ 494)), ((10642932909372422367413074434373822334905194535264267362182736997645461987966677768075277936259399436760029557907146458839302000861769273873839633685507 : Rat) / (4095 * 2 ^ 494))⟩
def q11EdgeS003G036082E2AtanShifted : QI := ⟨((10276031635878830864078023870466834417691258365584051236055791171100513453422551598808844781501791020070515935593337796809594444127904021387573670293359994995550380397 : Rat) / (390529632568359375 * 2 ^ 494)), ((2055206327179399488547622330867373394405515352334279561408022767580614058477733713106007709525685023315696067868386931691997180815810655497065995778447640167630938039 : Rat) / (78105926513671875 * 2 ^ 494))⟩
def q11EdgeS003G036082E2AtanPositive : QI := ⟨((10276031635878830864078023870466834417691258365584051236055791171100513453422551598808844781501791020070515935593337796809594444127904021387573670293359994995550380397 : Rat) / (390529632568359375 * 2 ^ 494)), ((2055206327179399488547622330867373394405515352334279561408022767580614058477733713106007709525685023315696067868386931691997180815810655497065995778447640167630938039 : Rat) / (78105926513671875 * 2 ^ 494))⟩
def q11EdgeS003G036082E2AtanValue : QI := ⟨((565657315811 : Rat) / 1099511627776), ((565657315813 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_5fb5f6d126bceda8 : q11EdgeS003G036082E2AtanSeries.lo = N3.frac (10642932909181931983771718205957894480411725734815365596523277456908670311848922094239379252038715041433285966469924704625294510944130801672710828631037) (((4095 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS003G036082E2AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_7d642cb3b83491c0 : q11EdgeS003G036082E2AtanSeries.hi = N3.frac (10642932909372422367413074434373822334905194535264267362182736997645461987966677768075277936259399436760029557907146458839302000861769273873839633685507) (((4095 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS003G036082E2AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G036082E2AtanSeries_exact : atser q11EdgeS003G036082E2AtanRatio = q11EdgeS003G036082E2AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G036082E2AtanRatio q11EdgeS003G036082E2AtanDown q11EdgeS003G036082E2AtanUp q11EdgeS003G036082E2AtanH0 q11EdgeS003G036082E2AtanP6 q11EdgeS003G036082E2AtanSeries
    q11EdgeS003G036082E2AtanDown_exact q11EdgeS003G036082E2AtanUp_exact q11EdgeS003G036082E2AtanH0_exact q11EdgeS003G036082E2AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G036082E2AtanDown = N3.frac (13979879353) (274877906944) := rfl
  have hBridge5 : q11EdgeS003G036082E2AtanUp = N3.frac (55919517413) (1099511627776) := rfl
  have hBridge6 : q11EdgeS003G036082E2AtanH0 = N3.frac (775059204480181352181721213099221038268317650994461344404277159435443388768469975775367118105726451285253067113149183) (((315 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_fc7c2ff08bd7c1b7
  have hBridge7 : q11EdgeS003G036082E2AtanP6 = N3.frac (55723845744587030883300022298941048283541278220404670701565655784676682710646833439167002702323196884460134036257373719841) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_60b50bb67dc0d453
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt10 : (0 : Int) * 274877906944 ≤ (13979879353 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 13979879353 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS003G036082E2AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((315 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt14 : (((315 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt15 : (13979879353 : Int) * (775059204480181352181721213099221038268317650994461344404277159435443388768469975775367118105726451285253067113149183 : Int) * (((315 * 2 ^ 418 : Nat) : Int) : Int) = (10835234170065092383060865891007913333270476803182930065993976346081044167044685511742464940401357687388669666315037578230518599 : Int) * 274877906944 * ((315 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G036082E2AtanDown * q11EdgeS003G036082E2AtanH0) = N3.frac (10835234170065092383060865891007913333270476803182930065993976346081044167044685511742464940401357687388669666315037578230518599) (((315 * 2 ^ 418 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (13979879353 : Int) * (55723845744587030883300022298941048283541278220404670701565655784676682710646833439167002702323196884460134036257373719841 : Int) * (((1 * 2 ^ 494 : Nat) : Int) : Int) = (779012640594509144557019334241405554663254805116663839245581736078106570407103740071040762597103265258018154365087012260010002342873 : Int) * 274877906944 * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS003G036082E2AtanDown * q11EdgeS003G036082E2AtanP6) = N3.frac (779012640594509144557019334241405554663254805116663839245581736078106570407103740071040762597103265258018154365087012260010002342873) (((1 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (779012640594509144557019334241405554663254805116663839245581736078106570407103740071040762597103265258018154365087012260010002342873 : Int) * 1 * (((13 * 2 ^ 494 : Nat) : Int) : Int) = (779012640594509144557019334241405554663254805116663839245581736078106570407103740071040762597103265258018154365087012260010002342873 : Int) * ((1 * 2 ^ 494 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS003G036082E2AtanDown * q11EdgeS003G036082E2AtanP6) / (13 : Rat)) = N3.frac (779012640594509144557019334241405554663254805116663839245581736078106570407103740071040762597103265258018154365087012260010002342873) (((13 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((315 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt30 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((4095 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt32 : ((10835234170065092383060865891007913333270476803182930065993976346081044167044685511742464940401357687388669666315037578230518599 : Int) * ((13 * 2 ^ 494 : Nat) : Int) - (779012640594509144557019334241405554663254805116663839245581736078106570407103740071040762597103265258018154365087012260010002342873 : Int) * ((315 * 2 ^ 418 : Nat) : Int)) * (((4095 * 2 ^ 494 : Nat) : Int) : Int) = (10642932909181931983771718205957894480411725734815365596523277456908670311848922094239379252038715041433285966469924704625294510944130801672710828631037 : Int) * ((315 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS003G036082E2AtanDown * q11EdgeS003G036082E2AtanH0) - ((q11EdgeS003G036082E2AtanDown * q11EdgeS003G036082E2AtanP6) / (13 : Rat))) = N3.frac (10642932909181931983771718205957894480411725734815365596523277456908670311848922094239379252038715041433285966469924704625294510944130801672710828631037) (((4095 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((315 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt35 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((4095 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt37 : ((10835234170065092383060865891007913333270476803182930065993976346081044167044685511742464940401357687388669666315037578230518599 : Int) * ((13 * 2 ^ 494 : Nat) : Int) + (779012640594509144557019334241405554663254805116663839245581736078106570407103740071040762597103265258018154365087012260010002342873 : Int) * ((315 * 2 ^ 418 : Nat) : Int)) * (((4095 * 2 ^ 494 : Nat) : Int) : Int) = (10642932909181932474549681780498655551333906306900865034373804680406889036565415823446518608514071286188966402644981817176731760948948525479012304641027 : Int) * ((315 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS003G036082E2AtanDown * q11EdgeS003G036082E2AtanH0) + ((q11EdgeS003G036082E2AtanDown * q11EdgeS003G036082E2AtanP6) / (13 : Rat))) = N3.frac (10642932909181932474549681780498655551333906306900865034373804680406889036565415823446518608514071286188966402644981817176731760948948525479012304641027) (((4095 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((55919517413 : Int) * 274877906944 - (13979879353 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge43 : (q11EdgeS003G036082E2AtanUp - q11EdgeS003G036082E2AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((4095 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((4095 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt47 : ((10642932909181932474549681780498655551333906306900865034373804680406889036565415823446518608514071286188966402644981817176731760948948525479012304641027 : Int) * 1099511627776 + (1 : Int) * ((4095 * 2 ^ 494 : Nat) : Int)) * (((4095 * 2 ^ 494 : Nat) : Int) : Int) = (10642932909372422367413074434373822334905194535264267362182736997645461987966677768075277936259399436760029557907146458839302000861769273873839633685507 : Int) * ((4095 * 2 ^ 494 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS003G036082E2AtanDown * q11EdgeS003G036082E2AtanH0) + ((q11EdgeS003G036082E2AtanDown * q11EdgeS003G036082E2AtanP6) / (13 : Rat))) + (q11EdgeS003G036082E2AtanUp - q11EdgeS003G036082E2AtanDown)) = N3.frac (10642932909372422367413074434373822334905194535264267362182736997645461987966677768075277936259399436760029557907146458839302000861769273873839633685507) (((4095 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS003G036082E2AtanSeries.lo = N3.frac (10642932909181931983771718205957894480411725734815365596523277456908670311848922094239379252038715041433285966469924704625294510944130801672710828631037) (((4095 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_5fb5f6d126bceda8
  have hBridge52 : q11EdgeS003G036082E2AtanSeries.hi = N3.frac (10642932909372422367413074434373822334905194535264267362182736997645461987966677768075277936259399436760029557907146458839302000861769273873839633685507) (((4095 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_7d642cb3b83491c0
  have hInt53 : (((4095 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt54 : (((4095 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt55 : (10642932909181931983771718205957894480411725734815365596523277456908670311848922094239379252038715041433285966469924704625294510944130801672710828631037 : Int) * ((4095 * 2 ^ 494 : Nat) : Int) = (10642932909181931983771718205957894480411725734815365596523277456908670311848922094239379252038715041433285966469924704625294510944130801672710828631037 : Int) * ((4095 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS003G036082E2AtanDown * q11EdgeS003G036082E2AtanH0) - ((q11EdgeS003G036082E2AtanDown * q11EdgeS003G036082E2AtanP6) / (13 : Rat))) = q11EdgeS003G036082E2AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((4095 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt58 : (((4095 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt59 : (10642932909372422367413074434373822334905194535264267362182736997645461987966677768075277936259399436760029557907146458839302000861769273873839633685507 : Int) * ((4095 * 2 ^ 494 : Nat) : Int) = (10642932909372422367413074434373822334905194535264267362182736997645461987966677768075277936259399436760029557907146458839302000861769273873839633685507 : Int) * ((4095 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS003G036082E2AtanDown * q11EdgeS003G036082E2AtanH0) + ((q11EdgeS003G036082E2AtanDown * q11EdgeS003G036082E2AtanP6) / (13 : Rat))) + (q11EdgeS003G036082E2AtanUp - q11EdgeS003G036082E2AtanDown)) = q11EdgeS003G036082E2AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_f976d95a6bdd99ca : q11EdgeS003G036082E2AtanShifted.lo = N3.frac (10276031635878830864078023870466834417691258365584051236055791171100513453422551598808844781501791020070515935593337796809594444127904021387573670293359994995550380397) (((390529632568359375 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS003G036082E2AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_cda6e2f2ce1544b1 : q11EdgeS003G036082E2AtanShifted.hi = N3.frac (2055206327179399488547622330867373394405515352334279561408022767580614058477733713106007709525685023315696067868386931691997180815810655497065995778447640167630938039) (((78105926513671875 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS003G036082E2AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G036082E2AtanShifted_exact : atanS q11EdgeS003G036082E2AtanReduced = q11EdgeS003G036082E2AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G036082E2AtanReduced q11EdgeS003G036082E2AtanRatio q11EdgeS003G036082E2AtanIndex q11EdgeS003G036082E2AtanSeries q11EdgeS003G036082E2AtanShifted
    q11EdgeS003G036082E2AtanIndex_exact q11EdgeS003G036082E2AtanRatio_exact q11EdgeS003G036082E2AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 2).lo = N3.frac (463647609000806116214) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 2).hi = N3.frac (463647609000806116215) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS003G036082E2AtanSeries.lo = N3.frac (10642932909181931983771718205957894480411725734815365596523277456908670311848922094239379252038715041433285966469924704625294510944130801672710828631037) (((4095 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_5fb5f6d126bceda8
  have hBridge9 : q11EdgeS003G036082E2AtanSeries.hi = N3.frac (10642932909372422367413074434373822334905194535264267362182736997645461987966677768075277936259399436760029557907146458839302000861769273873839633685507) (((4095 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_7d642cb3b83491c0
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((4095 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt12 : (((390529632568359375 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt13 : ((463647609000806116214 : Int) * ((4095 * 2 ^ 494 : Nat) : Int) + (10642932909181931983771718205957894480411725734815365596523277456908670311848922094239379252038715041433285966469924704625294510944130801672710828631037 : Int) * 1000000000000000000000) * (((390529632568359375 * 2 ^ 494 : Nat) : Int) : Int) = (10276031635878830864078023870466834417691258365584051236055791171100513453422551598808844781501791020070515935593337796809594444127904021387573670293359994995550380397 : Int) * 1000000000000000000000 * ((4095 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 2).lo + q11EdgeS003G036082E2AtanSeries.lo) = N3.frac (10276031635878830864078023870466834417691258365584051236055791171100513453422551598808844781501791020070515935593337796809594444127904021387573670293359994995550380397) (((390529632568359375 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((4095 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt17 : (((78105926513671875 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt18 : ((463647609000806116215 : Int) * ((4095 * 2 ^ 494 : Nat) : Int) + (10642932909372422367413074434373822334905194535264267362182736997645461987966677768075277936259399436760029557907146458839302000861769273873839633685507 : Int) * 1000000000000000000000) * (((78105926513671875 * 2 ^ 494 : Nat) : Int) : Int) = (2055206327179399488547622330867373394405515352334279561408022767580614058477733713106007709525685023315696067868386931691997180815810655497065995778447640167630938039 : Int) * 1000000000000000000000 * ((4095 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 2).hi + q11EdgeS003G036082E2AtanSeries.hi) = N3.frac (2055206327179399488547622330867373394405515352334279561408022767580614058477733713106007709525685023315696067868386931691997180815810655497065995778447640167630938039) (((78105926513671875 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS003G036082E2AtanShifted.lo = N3.frac (10276031635878830864078023870466834417691258365584051236055791171100513453422551598808844781501791020070515935593337796809594444127904021387573670293359994995550380397) (((390529632568359375 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_f976d95a6bdd99ca
  have hBridge21 : q11EdgeS003G036082E2AtanShifted.hi = N3.frac (2055206327179399488547622330867373394405515352334279561408022767580614058477733713106007709525685023315696067868386931691997180815810655497065995778447640167630938039) (((78105926513671875 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_cda6e2f2ce1544b1
  have hInt22 : (((390529632568359375 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt23 : (((390529632568359375 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt24 : (10276031635878830864078023870466834417691258365584051236055791171100513453422551598808844781501791020070515935593337796809594444127904021387573670293359994995550380397 : Int) * ((390529632568359375 * 2 ^ 494 : Nat) : Int) = (10276031635878830864078023870466834417691258365584051236055791171100513453422551598808844781501791020070515935593337796809594444127904021387573670293359994995550380397 : Int) * ((390529632568359375 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 2).lo + q11EdgeS003G036082E2AtanSeries.lo) = q11EdgeS003G036082E2AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((78105926513671875 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt27 : (((78105926513671875 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt28 : (2055206327179399488547622330867373394405515352334279561408022767580614058477733713106007709525685023315696067868386931691997180815810655497065995778447640167630938039 : Int) * ((78105926513671875 * 2 ^ 494 : Nat) : Int) = (2055206327179399488547622330867373394405515352334279561408022767580614058477733713106007709525685023315696067868386931691997180815810655497065995778447640167630938039 : Int) * ((78105926513671875 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 2).hi + q11EdgeS003G036082E2AtanSeries.hi) = q11EdgeS003G036082E2AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS003G036082E2AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_d616eee6d4266525 : q11EdgeS003G036082E2AtanPositive.lo = N3.frac (10276031635878830864078023870466834417691258365584051236055791171100513453422551598808844781501791020070515935593337796809594444127904021387573670293359994995550380397) (((390529632568359375 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS003G036082E2AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_9ba237baf0cdbbbb : q11EdgeS003G036082E2AtanPositive.hi = N3.frac (2055206327179399488547622330867373394405515352334279561408022767580614058477733713106007709525685023315696067868386931691997180815810655497065995778447640167630938039) (((78105926513671875 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS003G036082E2AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G036082E2AtanPositive_exact : atanP q11EdgeS003G036082E2AtanMagnitude = q11EdgeS003G036082E2AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G036082E2AtanMagnitude q11EdgeS003G036082E2AtanReduced q11EdgeS003G036082E2AtanShifted q11EdgeS003G036082E2AtanPositive
    q11EdgeS003G036082E2AtanReduced_exact q11EdgeS003G036082E2AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G036082E2AtanMagnitude = N3.frac (23034160034158003649) (40751696431250000000) := rfl
  have hInt5 : 0 < (40751696431250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 40751696431249999999 rfl
  have hInt6 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt7 : (23034160034158003649 : Int) * 1 ≤ (1 : Int) * 40751696431250000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 17717536397091996351 rfl
  have hBridge8 : q11EdgeS003G036082E2AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge4, hBridge2] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G036082E2AtanShifted.lo = N3.frac (10276031635878830864078023870466834417691258365584051236055791171100513453422551598808844781501791020070515935593337796809594444127904021387573670293359994995550380397) (((390529632568359375 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_f976d95a6bdd99ca
  have hBridge10 : q11EdgeS003G036082E2AtanShifted.hi = N3.frac (2055206327179399488547622330867373394405515352334279561408022767580614058477733713106007709525685023315696067868386931691997180815810655497065995778447640167630938039) (((78105926513671875 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_cda6e2f2ce1544b1
  have hBridge11 : q11EdgeS003G036082E2AtanPositive.lo = N3.frac (10276031635878830864078023870466834417691258365584051236055791171100513453422551598808844781501791020070515935593337796809594444127904021387573670293359994995550380397) (((390529632568359375 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_d616eee6d4266525
  have hBridge12 : q11EdgeS003G036082E2AtanPositive.hi = N3.frac (2055206327179399488547622330867373394405515352334279561408022767580614058477733713106007709525685023315696067868386931691997180815810655497065995778447640167630938039) (((78105926513671875 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_9ba237baf0cdbbbb
  have hInt13 : (((390529632568359375 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt14 : (((390529632568359375 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt15 : (10276031635878830864078023870466834417691258365584051236055791171100513453422551598808844781501791020070515935593337796809594444127904021387573670293359994995550380397 : Int) * ((390529632568359375 * 2 ^ 494 : Nat) : Int) = (10276031635878830864078023870466834417691258365584051236055791171100513453422551598808844781501791020070515935593337796809594444127904021387573670293359994995550380397 : Int) * ((390529632568359375 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge16 : q11EdgeS003G036082E2AtanShifted.lo = q11EdgeS003G036082E2AtanPositive.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (((78105926513671875 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt18 : (((78105926513671875 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt19 : (2055206327179399488547622330867373394405515352334279561408022767580614058477733713106007709525685023315696067868386931691997180815810655497065995778447640167630938039 : Int) * ((78105926513671875 * 2 ^ 494 : Nat) : Int) = (2055206327179399488547622330867373394405515352334279561408022767580614058477733713106007709525685023315696067868386931691997180815810655497065995778447640167630938039 : Int) * ((78105926513671875 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge20 : q11EdgeS003G036082E2AtanShifted.hi = q11EdgeS003G036082E2AtanPositive.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, q11AtanPFinish082, if_neg (not_lt_of_ge hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
theorem q11EdgeS003G036082E2AtanValue_exact : atanI q11EdgeS003G036082E2AtanArgument = q11EdgeS003G036082E2AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G036082E2AtanArgument q11EdgeS003G036082E2AtanMagnitude q11EdgeS003G036082E2AtanPositive q11EdgeS003G036082E2AtanValue
    q11EdgeS003G036082E2AtanMagnitude_exact q11EdgeS003G036082E2AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G036082E2AtanArgument = N3.frac (23034160034158003649) (40751696431250000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (40751696431250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 40751696431249999999 rfl
  have hInt7 : (0 : Int) * 40751696431250000000 ≤ (23034160034158003649 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 23034160034158003649 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G036082E2AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G036082E2AtanPositive.lo = N3.frac (10276031635878830864078023870466834417691258365584051236055791171100513453422551598808844781501791020070515935593337796809594444127904021387573670293359994995550380397) (((390529632568359375 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_d616eee6d4266525
  have hBridge10 : q11EdgeS003G036082E2AtanPositive.hi = N3.frac (2055206327179399488547622330867373394405515352334279561408022767580614058477733713106007709525685023315696067868386931691997180815810655497065995778447640167630938039) (((78105926513671875 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_9ba237baf0cdbbbb
  have hInt11 : 0 < ((390529632568359375 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 390529632568359375 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt12 : (565657315811 : Int) * ((390529632568359375 * 2 ^ 494 : Nat) : Int) ≤ (10276031635878830864078023870466834417691258365584051236055791171100513453422551598808844781501791020070515935593337796809594444127904021387573670293359994995550380397 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 121218253680732023558435261543203852710906433725889619735310767640485054349784768922411855587255874229941298810307829028312808468330603297898613916812627321471107072 rfl
  have hInt13 : (10276031635878830864078023870466834417691258365584051236055791171100513453422551598808844781501791020070515935593337796809594444127904021387573670293359994995550380397 : Int) * 1099511627776 < ((565657315811 : Int)+1) * ((390529632568359375 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 19853094736231749519422253263461508681727389494732011728340076341212479430754809316066109225733056034988013830786817359654280098417115534716567434083187372678528892927 rfl
  have hBridge14 : (rdn q11EdgeS003G036082E2AtanPositive.lo) = N3.frac (565657315811) 1099511627776 := root129_rdn_cert (565657315811 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((78105926513671875 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 78105926513671875 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt16 : ((565657315813 : Int)-1) * ((78105926513671875 * 2 ^ 494 : Nat) : Int) < (2055206327179399488547622330867373394405515352334279561408022767580614058477733713106007709525685023315696067868386931691997180815810655497065995778447640167630938039 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 24253947488422945313943476195019671056909648978506844910494173836778311775314007146639354736392575779399559688033319768590383111683422841798903897814188878687371263 rfl
  have hInt17 : (2055206327179399488547622330867373394405515352334279561408022767580614058477733713106007709525685023315696067868386931691997180815810655497065995778447640167630938039 : Int) * 1099511627776 ≤ (565657315813 : Int) * ((78105926513671875 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 3970608650494073363282194228805922835830749536713073424704583247933814585245604809851064861527669806064191466231391717967928198265405804761094305702185811121312628736 rfl
  have hBridge18 : (rup q11EdgeS003G036082E2AtanPositive.hi) = N3.frac (565657315813) 1099511627776 := root129_rup_cert (565657315813 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G036082E2AtanValue.lo = N3.frac (565657315811) (1099511627776) := rfl
  have hBridge20 : q11EdgeS003G036082E2AtanValue.hi = N3.frac (565657315813) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (565657315811 : Int) * 1099511627776 = (565657315811 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G036082E2AtanPositive.lo) = q11EdgeS003G036082E2AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (565657315813 : Int) * 1099511627776 = (565657315813 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G036082E2AtanPositive.hi) = q11EdgeS003G036082E2AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G036082E2 : EV := ⟨⟨((-50280326357 : Rat) / 274877906944), ((-12570081589 : Rat) / 68719476736)⟩, ⟨((-1237554657983 : Rat) / 2199023255552), ((-77347166123 : Rat) / 137438953472)⟩, ⟨((565657315811 : Rat) / 1099511627776), ((565657315813 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS003G036082E2AtU_exact : edge q11EdgeS003G036082E2U q11EdgeS003G036082Y = q11EdgeS003G036082E2 := by
  refine q11Edge082_exact q11EdgeS003G036082E2U q11EdgeS003G036082Y q11EdgeS003G036082E2LogArgument q11EdgeS003G036082E2AtanArgument q11EdgeS003G036082E2LogValue q11EdgeS003G036082E2AtanValue q11EdgeS003G036082E2
    q11EdgeS003G036082E2LogArgument_exact q11EdgeS003G036082E2AtanArgument_exact q11EdgeS003G036082E2LogValue_exact q11EdgeS003G036082E2AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G036082E2U = N3.frac (23034160034158003649) (82178501983928005000) := rfl
  have hBridge5 : q11EdgeS003G036082Y = N3.frac (8150339286250000) (16435700396785601) := rfl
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
  have hInt17 : 0 < (82178501983928005000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 82178501983928004999 rfl
  have hInt18 : (0 : Int) * 82178501983928005000 ≤ (23034160034158003649 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 23034160034158003649 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G036082E2U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (16435700396785601 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 16435700396785600 rfl
  have hInt22 : (0 : Int) * 16435700396785601 ≤ (8150339286250000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8150339286250000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G036082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G036082E2LogValue.lo = N3.frac (-1237554657983) (1099511627776) := rfl
  have hBridge25 : q11EdgeS003G036082E2LogValue.hi = N3.frac (-77347166123) (68719476736) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (-1237554657983 : Int) * (2199023255552 : Int) = (-1237554657983 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G036082E2LogValue.lo) = N3.frac (-1237554657983) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (-77347166123 : Int) * (137438953472 : Int) = (-77347166123 : Int) * 2 * 68719476736 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G036082E2LogValue.hi) = N3.frac (-77347166123) (137438953472) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G036082E2AtanValue.lo = N3.frac (565657315811) (1099511627776) := rfl
  have hBridge37 : q11EdgeS003G036082E2AtanValue.hi = N3.frac (565657315813) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((-1237554657983 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-3436577913535 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G036082E2LogValue.lo) - (1 : Rat)) = N3.frac (-3436577913535) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (82178501983928005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (36142487393816770467176906752000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (23034160034158003649 : Int) * (-3436577913535 : Int) * (36142487393816770467176906752000 : Int) = (-15831737126043599302120267297843 : Int) * 82178501983928005000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS003G036082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G036082E2LogValue.lo) - (1 : Rat))) = N3.frac (-15831737126043599302120267297843) (36142487393816770467176906752000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (16435700396785601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (1129452731056774077099278336 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (8150339286250000 : Int) * (565657315811 : Int) * (1129452731056774077099278336 : Int) = (288143690225569786243671875 : Int) * 16435700396785601 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS003G036082Y * q11EdgeS003G036082E2AtanValue.lo) = N3.frac (288143690225569786243671875) (1129452731056774077099278336) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (36142487393816770467176906752000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (1129452731056774077099278336 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (36142487393816770467176906752000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-15831737126043599302120267297843 : Int) * 1129452731056774077099278336 + (288143690225569786243671875 : Int) * 36142487393816770467176906752000) * (36142487393816770467176906752000 : Int) = (-6611139038825366142322767297843 : Int) * 36142487393816770467176906752000 * 1129452731056774077099278336 := rfl
  have hBridge57 : ((q11EdgeS003G036082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G036082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS003G036082Y * q11EdgeS003G036082E2AtanValue.lo)) = N3.frac (-6611139038825366142322767297843) (36142487393816770467176906752000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((-77347166123 : Int) * 1 - (1 : Int) * 137438953472) * (137438953472 : Int) = (-214786119595 : Int) * 137438953472 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G036082E2LogValue.hi) - (1 : Rat)) = N3.frac (-214786119595) (137438953472) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (82178501983928005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (2258905462113548154198556672000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (23034160034158003649 : Int) * (-214786119595 : Int) * (2258905462113548154198556672000 : Int) = (-989483570373406051376112080431 : Int) * 82178501983928005000 * 137438953472 := rfl
  have hBridge67 : (q11EdgeS003G036082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G036082E2LogValue.hi) - (1 : Rat))) = N3.frac (-989483570373406051376112080431) (2258905462113548154198556672000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (16435700396785601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (1129452731056774077099278336 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (8150339286250000 : Int) * (565657315813 : Int) * (1129452731056774077099278336 : Int) = (288143690226588578654453125 : Int) * 16435700396785601 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS003G036082Y * q11EdgeS003G036082E2AtanValue.hi) = N3.frac (288143690226588578654453125) (1129452731056774077099278336) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (2258905462113548154198556672000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1129452731056774077099278336 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (2258905462113548154198556672000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-989483570373406051376112080431 : Int) * 1129452731056774077099278336 + (288143690226588578654453125 : Int) * 2258905462113548154198556672000) * (2258905462113548154198556672000 : Int) = (-413196189920228894067205830431 : Int) * 2258905462113548154198556672000 * 1129452731056774077099278336 := rfl
  have hBridge77 : ((q11EdgeS003G036082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G036082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS003G036082Y * q11EdgeS003G036082E2AtanValue.hi)) = N3.frac (-413196189920228894067205830431) (2258905462113548154198556672000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (36142487393816770467176906752000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-201121305428 : Int) * 36142487393816770467176906752000 ≤ (-6611139038825366142322767297843 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 27124021653153354541049506168832 rfl
  have hInt80 : (-6611139038825366142322767297843 : Int) * 1099511627776 < ((-201121305428 : Int)+1) * 36142487393816770467176906752000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9018465740663415926127400583167 rfl
  have hBridge81 : (rdn ((q11EdgeS003G036082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G036082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS003G036082Y * q11EdgeS003G036082E2AtanValue.lo))) = N3.frac (-201121305428) 1099511627776 := root129_rdn_cert (-201121305428 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (2258905462113548154198556672000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-201121305424 : Int)-1) * 2258905462113548154198556672000 < (-413196189920228894067205830431 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1907569444671160766256899948543 rfl
  have hInt84 : (-413196189920228894067205830431 : Int) * 1099511627776 ≤ (-201121305424 : Int) * 2258905462113548154198556672000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 351336017442387387941656723456 rfl
  have hBridge85 : (rup ((q11EdgeS003G036082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G036082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS003G036082Y * q11EdgeS003G036082E2AtanValue.hi))) = N3.frac (-201121305424) 1099511627776 := root129_rup_cert (-201121305424 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G036082E2.g.lo = N3.frac (-50280326357) (274877906944) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-201121305428 : Int) * 274877906944 = (-50280326357 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G036082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G036082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS003G036082Y * q11EdgeS003G036082E2AtanValue.lo))) = q11EdgeS003G036082E2.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G036082E2.g.hi = N3.frac (-12570081589) (68719476736) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-201121305424 : Int) * 68719476736 = (-12570081589 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G036082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G036082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS003G036082Y * q11EdgeS003G036082E2AtanValue.hi))) = q11EdgeS003G036082E2.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G036082E2.l.lo = N3.frac (-1237554657983) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (-1237554657983 : Int) * 2199023255552 = (-1237554657983 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G036082E2LogValue.lo) = q11EdgeS003G036082E2.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G036082E2.l.hi = N3.frac (-77347166123) (137438953472) := rfl
  have hInt102 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (-77347166123 : Int) * 137438953472 = (-77347166123 : Int) * 137438953472 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G036082E2LogValue.hi) = q11EdgeS003G036082E2.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G036082E2.a.lo = N3.frac (565657315811) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (565657315811 : Int) * 1099511627776 = (565657315811 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS003G036082E2AtanValue.lo = q11EdgeS003G036082E2.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G036082E2.a.hi = N3.frac (565657315813) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (565657315813 : Int) * 1099511627776 = (565657315813 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS003G036082E2AtanValue.hi = q11EdgeS003G036082E2.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G036082E2_exact : edge (q11EdgeS003G036082X - 2) q11EdgeS003G036082Y = q11EdgeS003G036082E2 := by
  rw [q11EdgeS003G036082E2U_exact]
  exact q11EdgeS003G036082E2AtU_exact

end Li2Lean.P0.Q11Data
end
