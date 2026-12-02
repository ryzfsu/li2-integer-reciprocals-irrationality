/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S002G027.Coordinates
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
def q11EdgeS002G027082E2U : Rat := ((1958579545964160604489 : Rat) / 5034145872028573805000)
def q11EdgeS002G027082E2LogArgument : Rat := ((4731355675394396956026086826258593886951121 : Rat) / 25342624660862329788976982382332178025000000)
def q11EdgeS002G027082E2AtanArgument : Rat := ((1958579545964160604489 : Rat) / 946214477550000000000)
theorem q11EdgeS002G027082E2U_exact : q11EdgeS002G027082X - 2 = q11EdgeS002G027082E2U := by
  have hBridge1 : q11EdgeS002G027082X = N3.frac (12026871290021308214489) (5034145872028573805000) := rfl
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt3 : (5034145872028573805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5034145872028573805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12026871290021308214489 : Int) * 1 - (2 : Int) * 5034145872028573805000) * (5034145872028573805000 : Int) = (1958579545964160604489 : Int) * 5034145872028573805000 * 1 := rfl
  have hBridge7 : (q11EdgeS002G027082X - (2 : Rat)) = N3.frac (1958579545964160604489) (5034145872028573805000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS002G027082E2U = N3.frac (1958579545964160604489) (5034145872028573805000) := rfl
  have hInt9 : (5034145872028573805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5034145872028573805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1958579545964160604489 : Int) * 5034145872028573805000 = (1958579545964160604489 : Int) * 5034145872028573805000 := rfl
  have hBridge12 : (q11EdgeS002G027082X - (2 : Rat)) = q11EdgeS002G027082E2U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS002G027082E2LogArgument_exact : q11EdgeS002G027082E2U ^ 2 + q11EdgeS002G027082Y ^ 2 = q11EdgeS002G027082E2LogArgument := by
  have hBridge1 : q11EdgeS002G027082E2U = N3.frac (1958579545964160604489) (5034145872028573805000) := rfl
  have hInt2 : (5034145872028573805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5034145872028573805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25342624660862329788976982382332178025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1958579545964160604489 : Int) * (1958579545964160604489 : Int) * (25342624660862329788976982382332178025000000 : Int) = (3836033837869177502023586826258593886951121 : Int) * 5034145872028573805000 * 5034145872028573805000 := rfl
  have hBridge6 : (q11EdgeS002G027082E2U * q11EdgeS002G027082E2U) = N3.frac (3836033837869177502023586826258593886951121) (25342624660862329788976982382332178025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G027082E2U ^ 2) = (q11EdgeS002G027082E2U * q11EdgeS002G027082E2U) := pow_two q11EdgeS002G027082E2U
  have hBridge8 : (q11EdgeS002G027082E2U ^ 2) = N3.frac (3836033837869177502023586826258593886951121) (25342624660862329788976982382332178025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G027082Y = N3.frac (189242895510000000) (1006829174405714761) := rfl
  have hInt10 : (1006829174405714761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1006829174405714761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1013704986434493191559079295293287121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (189242895510000000 : Int) * (189242895510000000 : Int) * (1013704986434493191559079295293287121 : Int) = (35812873501008778160100000000000000 : Int) * 1006829174405714761 * 1006829174405714761 := rfl
  have hBridge14 : (q11EdgeS002G027082Y * q11EdgeS002G027082Y) = N3.frac (35812873501008778160100000000000000) (1013704986434493191559079295293287121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS002G027082Y ^ 2) = (q11EdgeS002G027082Y * q11EdgeS002G027082Y) := pow_two q11EdgeS002G027082Y
  have hBridge16 : (q11EdgeS002G027082Y ^ 2) = N3.frac (35812873501008778160100000000000000) (1013704986434493191559079295293287121) := hBridge15.trans hBridge14
  have hInt17 : (25342624660862329788976982382332178025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1013704986434493191559079295293287121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (25342624660862329788976982382332178025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((3836033837869177502023586826258593886951121 : Int) * 1013704986434493191559079295293287121 + (35812873501008778160100000000000000 : Int) * 25342624660862329788976982382332178025000000) * (25342624660862329788976982382332178025000000 : Int) = (4731355675394396956026086826258593886951121 : Int) * 25342624660862329788976982382332178025000000 * 1013704986434493191559079295293287121 := rfl
  have hBridge21 : ((q11EdgeS002G027082E2U ^ 2) + (q11EdgeS002G027082Y ^ 2)) = N3.frac (4731355675394396956026086826258593886951121) (25342624660862329788976982382332178025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G027082E2LogArgument = N3.frac (4731355675394396956026086826258593886951121) (25342624660862329788976982382332178025000000) := rfl
  have hInt23 : (25342624660862329788976982382332178025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25342624660862329788976982382332178025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4731355675394396956026086826258593886951121 : Int) * 25342624660862329788976982382332178025000000 = (4731355675394396956026086826258593886951121 : Int) * 25342624660862329788976982382332178025000000 := rfl
  have hBridge26 : ((q11EdgeS002G027082E2U ^ 2) + (q11EdgeS002G027082Y ^ 2)) = q11EdgeS002G027082E2LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G027082E2AtanArgument_exact : q11EdgeS002G027082E2U / q11EdgeS002G027082Y = q11EdgeS002G027082E2AtanArgument := by
  have hBridge1 : q11EdgeS002G027082E2U = N3.frac (1958579545964160604489) (5034145872028573805000) := rfl
  have hBridge2 : q11EdgeS002G027082Y = N3.frac (189242895510000000) (1006829174405714761) := rfl
  have hInt3 : (5034145872028573805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1006829174405714761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (946214477550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (189242895510000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1958579545964160604489 : Int) * 1006829174405714761 * (946214477550000000000 : Int) = (1958579545964160604489 : Int) * 5034145872028573805000 * (189242895510000000 : Int) := rfl
  have hBridge8 : (q11EdgeS002G027082E2U / q11EdgeS002G027082Y) = N3.frac (1958579545964160604489) (946214477550000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G027082E2AtanArgument = N3.frac (1958579545964160604489) (946214477550000000000) := rfl
  have hInt10 : (946214477550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (946214477550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1958579545964160604489 : Int) * 946214477550000000000 = (1958579545964160604489 : Int) * 946214477550000000000 := rfl
  have hBridge13 : (q11EdgeS002G027082E2U / q11EdgeS002G027082Y) = q11EdgeS002G027082E2AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G027082E2LogK : Int := -2
def q11EdgeS002G027082E2LogDown : Rat := ((410547893113 : Rat) / 549755813888)
def q11EdgeS002G027082E2LogUp : Rat := ((821095786227 : Rat) / 1099511627776)
def q11EdgeS002G027082E2LogY : Rat := ((-139207920775 : Rat) / 960303707001)
theorem q11EdgeS002G027082E2LogK_exact : logRed q11EdgeS002G027082E2LogArgument = q11EdgeS002G027082E2LogK := by
  have hBridge1 : q11EdgeS002G027082E2LogArgument = N3.frac (4731355675394396956026086826258593886951121) (25342624660862329788976982382332178025000000) := rfl
  have hInt2 : (25342624660862329788976982382332178025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-12079399575389027500740405856618250747464719 : Int) * 4731355675394396956026086826258593886951121 + (2255170350395302877407327515684125699533657 : Int) * 25342624660862329788976982382332178025000000 = 1 := rfl
  have hBridge4 : q11EdgeS002G027082E2LogArgument.num = (4731355675394396956026086826258593886951121 : Int) ∧ q11EdgeS002G027082E2LogArgument.den = (25342624660862329788976982382332178025000000 : Nat) := N3.canonical hInt2 (-12079399575389027500740405856618250747464719) (2255170350395302877407327515684125699533657) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 141 ≤ 4731355675394396956026086826258593886951121 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (4731355675394396956026086826258593886951121 : Nat) < 2 ^ (141 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 4731355675394396956026086826258593886951121 = 141 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 25342624660862329788976982382332178025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (25342624660862329788976982382332178025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 25342624660862329788976982382332178025000000 = 144 := N3.log2 hInt8 hInt9
  have hInt11 : (-3 : Int) < 0 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt12 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge13 : ((2 : Rat) ^ 3) = 8 := by exact_mod_cast hInt12
  have hBridge14 : ((1 : Rat) / 8) = N3.frac (1) (8) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge15 : pow2z (-3 : Int) = ((1 : Rat) / 8) := by rw [root129_pow2z_neg _ hInt11]; change 1 / (2 : Rat) ^ 3 = ((1 : Rat) / 8); rw [hBridge13]
  have hBridge16 : pow2z (-3 : Int) = ((1 : Rat) / 8) := hBridge15
  have hBridge17 : pow2z (-3 : Int) = N3.frac (1) (8) := hBridge16.trans hBridge14
  have hInt18 : (25342624660862329788976982382332178025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3167828082607791223622122797791522253125000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (4731355675394396956026086826258593886951121 : Int) * 8 * (3167828082607791223622122797791522253125000 : Int) = (4731355675394396956026086826258593886951121 : Int) * 25342624660862329788976982382332178025000000 * (1 : Int) := rfl
  have hBridge23 : (q11EdgeS002G027082E2LogArgument / pow2z (-3 : Int)) = N3.frac (4731355675394396956026086826258593886951121) (3167828082607791223622122797791522253125000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge17).trans (N3.div hInt18 hInt21 hInt19 hInt20 hInt22)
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
  have hInt41 : 0 < (3167828082607791223622122797791522253125000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3167828082607791223622122797791522253124999 rfl
  have hInt42 : (4 : Int) * 3167828082607791223622122797791522253125000 < (4731355675394396956026086826258593886951121 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1522754695752025973589769287609692648353362 rfl
  have hBridge43 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS002G027082E2LogArgument / pow2z (-3 : Int)) := by simpa only [hBridge31, hBridge23] using N3.lt hInt40 hInt41 hInt42
  have hInt44 : (141 : Int) - 144 = -3 := rfl
  have he : (Nat.log2 q11EdgeS002G027082E2LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G027082E2LogArgument.den : Int) = -3 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 4731355675394396956026086826258593886951121 : Int) - (Nat.log2 25342624660862329788976982382332178025000000 : Int)) = -3
    rw [hBridge7, hBridge10]
    exact hInt44
  exact root129_logRed_upper q11EdgeS002G027082E2LogArgument (-3) he hBridge43
theorem q11EdgeS002G027082E2LogDown_exact : rdn (q11EdgeS002G027082E2LogArgument / pow2z q11EdgeS002G027082E2LogK) = q11EdgeS002G027082E2LogDown := by
  have hInt1 : (-2 : Int) < 0 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1 rfl
  have hInt2 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge3 : ((2 : Rat) ^ 2) = 4 := by exact_mod_cast hInt2
  have hBridge4 : ((1 : Rat) / 4) = N3.frac (1) (4) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : pow2z (-2 : Int) = ((1 : Rat) / 4) := by rw [root129_pow2z_neg _ hInt1]; change 1 / (2 : Rat) ^ 2 = ((1 : Rat) / 4); rw [hBridge3]
  have hBridge6 : pow2z (-2 : Int) = ((1 : Rat) / 4) := hBridge5
  have hBridge7 : pow2z (-2 : Int) = N3.frac (1) (4) := hBridge6.trans hBridge4
  have hBridge8 : pow2z q11EdgeS002G027082E2LogK = pow2z (-2 : Int) := by simp only [q11EdgeS002G027082E2LogK]
  have hBridge9 : pow2z q11EdgeS002G027082E2LogK = N3.frac (1) (4) := hBridge8.trans hBridge7
  have hBridge10 : q11EdgeS002G027082E2LogArgument = N3.frac (4731355675394396956026086826258593886951121) (25342624660862329788976982382332178025000000) := rfl
  have hInt11 : (25342624660862329788976982382332178025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (6335656165215582447244245595583044506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (4731355675394396956026086826258593886951121 : Int) * 4 * (6335656165215582447244245595583044506250000 : Int) = (4731355675394396956026086826258593886951121 : Int) * 25342624660862329788976982382332178025000000 * (1 : Int) := rfl
  have hBridge16 : (q11EdgeS002G027082E2LogArgument / pow2z q11EdgeS002G027082E2LogK) = N3.frac (4731355675394396956026086826258593886951121) (6335656165215582447244245595583044506250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge9).trans (N3.div hInt11 hInt14 hInt12 hInt13 hInt15)
  have hInt17 : 0 < (6335656165215582447244245595583044506250000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt18 : (821095786226 : Int) * 6335656165215582447244245595583044506250000 ≤ (4731355675394396956026086826258593886951121 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4816445603603214299598702816456255545436896 rfl
  have hInt19 : (4731355675394396956026086826258593886951121 : Int) * 1099511627776 < ((821095786226 : Int)+1) * 6335656165215582447244245595583044506250000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1519210561612368147645542779126788960813103 rfl
  have hBridge20 : (rdn (q11EdgeS002G027082E2LogArgument / pow2z q11EdgeS002G027082E2LogK)) = N3.frac (821095786226) 1099511627776 := root129_rdn_cert (821095786226 : Int) hInt17 hBridge16 hInt18 hInt19
  have hBridge21 : q11EdgeS002G027082E2LogDown = N3.frac (410547893113) (549755813888) := rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (821095786226 : Int) * 549755813888 = (410547893113 : Int) * 1099511627776 := rfl
  have hBridge25 : (rdn (q11EdgeS002G027082E2LogArgument / pow2z q11EdgeS002G027082E2LogK)) = q11EdgeS002G027082E2LogDown := by simpa only [hBridge20, hBridge21] using N3.eq hInt22 hInt23 hInt24
  exact hBridge25
theorem q11EdgeS002G027082E2LogUp_exact : rup (q11EdgeS002G027082E2LogArgument / pow2z q11EdgeS002G027082E2LogK) = q11EdgeS002G027082E2LogUp := by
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
  have hBridge15 : pow2z q11EdgeS002G027082E2LogK = pow2z (-2 : Int) := by simp only [q11EdgeS002G027082E2LogK]
  have hBridge16 : pow2z q11EdgeS002G027082E2LogK = N3.frac (1) (4) := hBridge15.trans hBridge14
  have hBridge17 : q11EdgeS002G027082E2LogArgument = N3.frac (4731355675394396956026086826258593886951121) (25342624660862329788976982382332178025000000) := rfl
  have hInt18 : (25342624660862329788976982382332178025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (6335656165215582447244245595583044506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (4731355675394396956026086826258593886951121 : Int) * 4 * (6335656165215582447244245595583044506250000 : Int) = (4731355675394396956026086826258593886951121 : Int) * 25342624660862329788976982382332178025000000 * (1 : Int) := rfl
  have hBridge23 : (q11EdgeS002G027082E2LogArgument / pow2z q11EdgeS002G027082E2LogK) = N3.frac (4731355675394396956026086826258593886951121) (6335656165215582447244245595583044506250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge17 hBridge16).trans (N3.div hInt18 hInt21 hInt19 hInt20 hInt22)
  have hInt24 : 0 < (6335656165215582447244245595583044506250000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt25 : ((821095786227 : Int)-1) * 6335656165215582447244245595583044506250000 < (4731355675394396956026086826258593886951121 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4816445603603214299598702816456255545436895 rfl
  have hInt26 : (4731355675394396956026086826258593886951121 : Int) * 1099511627776 ≤ (821095786227 : Int) * 6335656165215582447244245595583044506250000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1519210561612368147645542779126788960813104 rfl
  have hBridge27 : (rup (q11EdgeS002G027082E2LogArgument / pow2z q11EdgeS002G027082E2LogK)) = N3.frac (821095786227) 1099511627776 := root129_rup_cert (821095786227 : Int) hInt24 hBridge23 hInt25 hInt26
  have hBridge28 : q11EdgeS002G027082E2LogUp = N3.frac (821095786227) (1099511627776) := rfl
  have hInt29 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (821095786227 : Int) * 1099511627776 = (821095786227 : Int) * 1099511627776 := rfl
  have hBridge32 : (rup (q11EdgeS002G027082E2LogArgument / pow2z q11EdgeS002G027082E2LogK)) = q11EdgeS002G027082E2LogUp := by simpa only [hBridge27, hBridge28] using N3.eq hInt29 hInt30 hInt31
  exact hBridge32
theorem q11EdgeS002G027082E2LogY_exact : logCoordinate q11EdgeS002G027082E2LogDown = q11EdgeS002G027082E2LogY := by
  have hBridge1 : q11EdgeS002G027082E2LogDown = N3.frac (410547893113) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((410547893113 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-139207920775 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS002G027082E2LogDown - (1 : Rat)) = N3.frac (-139207920775) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((410547893113 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (960303707001 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS002G027082E2LogDown + (1 : Rat)) = N3.frac (960303707001) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (960303707001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (960303707001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-139207920775 : Int) * 549755813888 * (960303707001 : Int) = (-139207920775 : Int) * 549755813888 * (960303707001 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G027082E2LogDown - (1 : Rat)) / (q11EdgeS002G027082E2LogDown + (1 : Rat))) = N3.frac (-139207920775) (960303707001) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G027082E2LogDown = ((q11EdgeS002G027082E2LogDown - (1 : Rat)) / (q11EdgeS002G027082E2LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G027082E2LogDown = N3.frac (-139207920775) (960303707001) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G027082E2LogY = N3.frac (-139207920775) (960303707001) := rfl
  have hInt23 : (960303707001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (960303707001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-139207920775 : Int) * 960303707001 = (-139207920775 : Int) * 960303707001 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G027082E2LogDown = q11EdgeS002G027082E2LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G027082E2LogH0 : Rat := ((671670414624320092297646995256628598962952909889424171318477656702321097388510827623830306931426506447564790298103436876 : Rat) / 666938907025659093162357775790939907962741865435980588594762856004134205405383270262844596415780354041963836146242070001)
def q11EdgeS002G027082E2LogH1 : Rat := ((244158387573800978353293687612170469689665191819724104935076703853438951202606277043195117710667 : Rat) / 723217360742436551744626449529008514320675512227371198357538366248296223448555386577662201656001)
def q11EdgeS002G027082E2LogH2 : Rat := ((796212044656285690766931292157667901094435360334223123619648713322001376 : Rat) / 3921223858508022210290191017139225672997062918620288332859373747786210005)
def q11EdgeS002G027082E2LogH3 : Rat := ((864560398621443643097067822751368313100976470501 : Rat) / 5952953105508172154518295763417881866250161796007)
def q11EdgeS002G027082E2LogH4 : Rat := ((104226514276131061716764 : Rat) / 922183209679862456414001)
def q11EdgeS002G027082E2LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G027082E2LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G027082E2LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G027082E2LogP1 : Rat := ((19378845206498676600625 : Rat) / 922183209679862456414001)
def q11EdgeS002G027082E2LogP2 : Rat := ((375539641537436735738980994059510905750390625 : Rat) / 850421872215453164931185109059697409464308828001)
def q11EdgeS002G027082E2LogP3 : Rat := ((7277524582257987187745460704109578884024755413338313311640869140625 : Rat) / 784244771701604442058038203427845134599412583724057666571874749557242001)
def q11EdgeS002G027082E2LogP4 : Rat := ((141030022366066478888095829351635007257061845192479467523288257804794375957617340087890625 : Rat) / 723217360742436551744626449529008514320675512227371198357538366248296223448555386577662201656001)
def q11EdgeS002G027082E2LogP5 : Rat := ((2732998972901048533617453824144205106605601591558493682953083007796155052766107934374353701163177585601806640625 : Rat) / 666938907025659093162357775790939907962741865435980588594762856004134205405383270262844596415780354041963836146242070001)
def q11EdgeS002G027082E2LogP6 : Rat := ((52962364045369290925383836255185789090016820087674132510738115894211159915220404757987827039060043868343665749425849974155426025390625 : Rat) / 615039861941301671481026672228614731879480975817587317217837579906619862486766934234984214305257597267223485495540248463617592218784145678484001)
theorem q11EdgeS002G027082E2LogH6_exact : hsum (q11EdgeS002G027082E2LogY ^ 2) 6 0 = q11EdgeS002G027082E2LogH6 := by
  have hBridge1 : q11EdgeS002G027082E2LogY = N3.frac (-139207920775) (960303707001) := rfl
  have hInt2 : (960303707001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (960303707001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (922183209679862456414001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-139207920775 : Int) * (-139207920775 : Int) * (922183209679862456414001 : Int) = (19378845206498676600625 : Int) * 960303707001 * 960303707001 := rfl
  have hBridge6 : (q11EdgeS002G027082E2LogY * q11EdgeS002G027082E2LogY) = N3.frac (19378845206498676600625) (922183209679862456414001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G027082E2LogY ^ 2) = (q11EdgeS002G027082E2LogY * q11EdgeS002G027082E2LogY) := pow_two q11EdgeS002G027082E2LogY
  have hBridge8 : (q11EdgeS002G027082E2LogY ^ 2) = N3.frac (19378845206498676600625) (922183209679862456414001) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G027082E2LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G027082E2LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G027082E2LogH5_exact : hsum (q11EdgeS002G027082E2LogY ^ 2) 5 1 = q11EdgeS002G027082E2LogH5 := by
  have hBridge1 : q11EdgeS002G027082E2LogY = N3.frac (-139207920775) (960303707001) := rfl
  have hInt2 : (960303707001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (960303707001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (922183209679862456414001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-139207920775 : Int) * (-139207920775 : Int) * (922183209679862456414001 : Int) = (19378845206498676600625 : Int) * 960303707001 * 960303707001 := rfl
  have hBridge6 : (q11EdgeS002G027082E2LogY * q11EdgeS002G027082E2LogY) = N3.frac (19378845206498676600625) (922183209679862456414001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G027082E2LogY ^ 2) = (q11EdgeS002G027082E2LogY * q11EdgeS002G027082E2LogY) := pow_two q11EdgeS002G027082E2LogY
  have hBridge8 : (q11EdgeS002G027082E2LogY ^ 2) = N3.frac (19378845206498676600625) (922183209679862456414001) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G027082E2LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G027082E2LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (922183209679862456414001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (19378845206498676600625 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 922183209679862456414001 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G027082E2LogY ^ 2) * q11EdgeS002G027082E2LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G027082E2LogY ^ 2) * q11EdgeS002G027082E2LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G027082E2LogY ^ 2) * q11EdgeS002G027082E2LogH6)) = q11EdgeS002G027082E2LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G027082E2LogY ^ 2) 5 0 q11EdgeS002G027082E2LogH6 q11EdgeS002G027082E2LogH5 q11EdgeS002G027082E2LogH6_exact hBridge32
theorem q11EdgeS002G027082E2LogH4_exact : hsum (q11EdgeS002G027082E2LogY ^ 2) 4 2 = q11EdgeS002G027082E2LogH4 := by
  have hBridge1 : q11EdgeS002G027082E2LogY = N3.frac (-139207920775) (960303707001) := rfl
  have hInt2 : (960303707001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (960303707001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (922183209679862456414001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-139207920775 : Int) * (-139207920775 : Int) * (922183209679862456414001 : Int) = (19378845206498676600625 : Int) * 960303707001 * 960303707001 := rfl
  have hBridge6 : (q11EdgeS002G027082E2LogY * q11EdgeS002G027082E2LogY) = N3.frac (19378845206498676600625) (922183209679862456414001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G027082E2LogY ^ 2) = (q11EdgeS002G027082E2LogY * q11EdgeS002G027082E2LogY) := pow_two q11EdgeS002G027082E2LogY
  have hBridge8 : (q11EdgeS002G027082E2LogY ^ 2) = N3.frac (19378845206498676600625) (922183209679862456414001) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G027082E2LogH4 = N3.frac (104226514276131061716764) (922183209679862456414001) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G027082E2LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (922183209679862456414001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (922183209679862456414001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (19378845206498676600625 : Int) * (1 : Int) * (922183209679862456414001 : Int) = (1761713200590788781875 : Int) * 922183209679862456414001 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G027082E2LogY ^ 2) * q11EdgeS002G027082E2LogH5) = N3.frac (1761713200590788781875) (922183209679862456414001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (922183209679862456414001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (922183209679862456414001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 922183209679862456414001 + (1761713200590788781875 : Int) * 9) * (922183209679862456414001 : Int) = (104226514276131061716764 : Int) * 9 * 922183209679862456414001 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G027082E2LogY ^ 2) * q11EdgeS002G027082E2LogH5)) = N3.frac (104226514276131061716764) (922183209679862456414001) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (922183209679862456414001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (922183209679862456414001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (104226514276131061716764 : Int) * 922183209679862456414001 = (104226514276131061716764 : Int) * 922183209679862456414001 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G027082E2LogY ^ 2) * q11EdgeS002G027082E2LogH5)) = q11EdgeS002G027082E2LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G027082E2LogY ^ 2) 4 1 q11EdgeS002G027082E2LogH5 q11EdgeS002G027082E2LogH4 q11EdgeS002G027082E2LogH5_exact hBridge32
theorem q11EdgeS002G027082E2LogH3_exact : hsum (q11EdgeS002G027082E2LogY ^ 2) 3 3 = q11EdgeS002G027082E2LogH3 := by
  have hBridge1 : q11EdgeS002G027082E2LogY = N3.frac (-139207920775) (960303707001) := rfl
  have hInt2 : (960303707001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (960303707001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (922183209679862456414001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-139207920775 : Int) * (-139207920775 : Int) * (922183209679862456414001 : Int) = (19378845206498676600625 : Int) * 960303707001 * 960303707001 := rfl
  have hBridge6 : (q11EdgeS002G027082E2LogY * q11EdgeS002G027082E2LogY) = N3.frac (19378845206498676600625) (922183209679862456414001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G027082E2LogY ^ 2) = (q11EdgeS002G027082E2LogY * q11EdgeS002G027082E2LogY) := pow_two q11EdgeS002G027082E2LogY
  have hBridge8 : (q11EdgeS002G027082E2LogY ^ 2) = N3.frac (19378845206498676600625) (922183209679862456414001) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G027082E2LogH3 = N3.frac (864560398621443643097067822751368313100976470501) (5952953105508172154518295763417881866250161796007) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G027082E2LogH4 = N3.frac (104226514276131061716764) (922183209679862456414001) := rfl
  have hInt19 : (922183209679862456414001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (922183209679862456414001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (850421872215453164931185109059697409464308828001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (19378845206498676600625 : Int) * (104226514276131061716764 : Int) * (850421872215453164931185109059697409464308828001 : Int) = (2019789486570068309411816241667271948095377500 : Int) * 922183209679862456414001 * 922183209679862456414001 := rfl
  have hBridge23 : ((q11EdgeS002G027082E2LogY ^ 2) * q11EdgeS002G027082E2LogH4) = N3.frac (2019789486570068309411816241667271948095377500) (850421872215453164931185109059697409464308828001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (850421872215453164931185109059697409464308828001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (5952953105508172154518295763417881866250161796007 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 850421872215453164931185109059697409464308828001 + (2019789486570068309411816241667271948095377500 : Int) * 7) * (5952953105508172154518295763417881866250161796007 : Int) = (864560398621443643097067822751368313100976470501 : Int) * 7 * 850421872215453164931185109059697409464308828001 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G027082E2LogY ^ 2) * q11EdgeS002G027082E2LogH4)) = N3.frac (864560398621443643097067822751368313100976470501) (5952953105508172154518295763417881866250161796007) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (5952953105508172154518295763417881866250161796007 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (5952953105508172154518295763417881866250161796007 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (864560398621443643097067822751368313100976470501 : Int) * 5952953105508172154518295763417881866250161796007 = (864560398621443643097067822751368313100976470501 : Int) * 5952953105508172154518295763417881866250161796007 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G027082E2LogY ^ 2) * q11EdgeS002G027082E2LogH4)) = q11EdgeS002G027082E2LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G027082E2LogY ^ 2) 3 2 q11EdgeS002G027082E2LogH4 q11EdgeS002G027082E2LogH3 q11EdgeS002G027082E2LogH4_exact hBridge32
theorem q11EdgeS002G027082E2LogH2_exact : hsum (q11EdgeS002G027082E2LogY ^ 2) 2 4 = q11EdgeS002G027082E2LogH2 := by
  have hBridge1 : q11EdgeS002G027082E2LogY = N3.frac (-139207920775) (960303707001) := rfl
  have hInt2 : (960303707001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (960303707001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (922183209679862456414001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-139207920775 : Int) * (-139207920775 : Int) * (922183209679862456414001 : Int) = (19378845206498676600625 : Int) * 960303707001 * 960303707001 := rfl
  have hBridge6 : (q11EdgeS002G027082E2LogY * q11EdgeS002G027082E2LogY) = N3.frac (19378845206498676600625) (922183209679862456414001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G027082E2LogY ^ 2) = (q11EdgeS002G027082E2LogY * q11EdgeS002G027082E2LogY) := pow_two q11EdgeS002G027082E2LogY
  have hBridge8 : (q11EdgeS002G027082E2LogY ^ 2) = N3.frac (19378845206498676600625) (922183209679862456414001) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G027082E2LogH2 = N3.frac (796212044656285690766931292157667901094435360334223123619648713322001376) (3921223858508022210290191017139225672997062918620288332859373747786210005) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G027082E2LogH3 = N3.frac (864560398621443643097067822751368313100976470501) (5952953105508172154518295763417881866250161796007) := rfl
  have hInt19 : (922183209679862456414001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (5952953105508172154518295763417881866250161796007 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (784244771701604442058038203427845134599412583724057666571874749557242001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (19378845206498676600625 : Int) * (864560398621443643097067822751368313100976470501 : Int) * (784244771701604442058038203427845134599412583724057666571874749557242001 : Int) = (2393454590936249741778617745964553299004555322033091409554792752951875 : Int) * 922183209679862456414001 * 5952953105508172154518295763417881866250161796007 := rfl
  have hBridge23 : ((q11EdgeS002G027082E2LogY ^ 2) * q11EdgeS002G027082E2LogH3) = N3.frac (2393454590936249741778617745964553299004555322033091409554792752951875) (784244771701604442058038203427845134599412583724057666571874749557242001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (784244771701604442058038203427845134599412583724057666571874749557242001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (3921223858508022210290191017139225672997062918620288332859373747786210005 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 784244771701604442058038203427845134599412583724057666571874749557242001 + (2393454590936249741778617745964553299004555322033091409554792752951875 : Int) * 5) * (3921223858508022210290191017139225672997062918620288332859373747786210005 : Int) = (796212044656285690766931292157667901094435360334223123619648713322001376 : Int) * 5 * 784244771701604442058038203427845134599412583724057666571874749557242001 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G027082E2LogY ^ 2) * q11EdgeS002G027082E2LogH3)) = N3.frac (796212044656285690766931292157667901094435360334223123619648713322001376) (3921223858508022210290191017139225672997062918620288332859373747786210005) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (3921223858508022210290191017139225672997062918620288332859373747786210005 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3921223858508022210290191017139225672997062918620288332859373747786210005 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (796212044656285690766931292157667901094435360334223123619648713322001376 : Int) * 3921223858508022210290191017139225672997062918620288332859373747786210005 = (796212044656285690766931292157667901094435360334223123619648713322001376 : Int) * 3921223858508022210290191017139225672997062918620288332859373747786210005 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G027082E2LogY ^ 2) * q11EdgeS002G027082E2LogH3)) = q11EdgeS002G027082E2LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G027082E2LogY ^ 2) 2 3 q11EdgeS002G027082E2LogH3 q11EdgeS002G027082E2LogH2 q11EdgeS002G027082E2LogH3_exact hBridge32
theorem q11EdgeS002G027082E2LogH1_exact : hsum (q11EdgeS002G027082E2LogY ^ 2) 1 5 = q11EdgeS002G027082E2LogH1 := by
  have hBridge1 : q11EdgeS002G027082E2LogY = N3.frac (-139207920775) (960303707001) := rfl
  have hInt2 : (960303707001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (960303707001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (922183209679862456414001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-139207920775 : Int) * (-139207920775 : Int) * (922183209679862456414001 : Int) = (19378845206498676600625 : Int) * 960303707001 * 960303707001 := rfl
  have hBridge6 : (q11EdgeS002G027082E2LogY * q11EdgeS002G027082E2LogY) = N3.frac (19378845206498676600625) (922183209679862456414001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G027082E2LogY ^ 2) = (q11EdgeS002G027082E2LogY * q11EdgeS002G027082E2LogY) := pow_two q11EdgeS002G027082E2LogY
  have hBridge8 : (q11EdgeS002G027082E2LogY ^ 2) = N3.frac (19378845206498676600625) (922183209679862456414001) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G027082E2LogH1 = N3.frac (244158387573800978353293687612170469689665191819724104935076703853438951202606277043195117710667) (723217360742436551744626449529008514320675512227371198357538366248296223448555386577662201656001) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G027082E2LogH2 = N3.frac (796212044656285690766931292157667901094435360334223123619648713322001376) (3921223858508022210290191017139225672997062918620288332859373747786210005) := rfl
  have hInt19 : (922183209679862456414001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3921223858508022210290191017139225672997062918620288332859373747786210005 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (723217360742436551744626449529008514320675512227371198357538366248296223448555386577662201656001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (19378845206498676600625 : Int) * (796212044656285690766931292157667901094435360334223123619648713322001376 : Int) * (723217360742436551744626449529008514320675512227371198357538366248296223448555386577662201656001 : Int) = (3085933992988794438418204435834298249440021077267038815897248437340210053087814850641050492000 : Int) * 922183209679862456414001 * 3921223858508022210290191017139225672997062918620288332859373747786210005 := rfl
  have hBridge23 : ((q11EdgeS002G027082E2LogY ^ 2) * q11EdgeS002G027082E2LogH2) = N3.frac (3085933992988794438418204435834298249440021077267038815897248437340210053087814850641050492000) (723217360742436551744626449529008514320675512227371198357538366248296223448555386577662201656001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (723217360742436551744626449529008514320675512227371198357538366248296223448555386577662201656001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (723217360742436551744626449529008514320675512227371198357538366248296223448555386577662201656001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 723217360742436551744626449529008514320675512227371198357538366248296223448555386577662201656001 + (3085933992988794438418204435834298249440021077267038815897248437340210053087814850641050492000 : Int) * 3) * (723217360742436551744626449529008514320675512227371198357538366248296223448555386577662201656001 : Int) = (244158387573800978353293687612170469689665191819724104935076703853438951202606277043195117710667 : Int) * 3 * 723217360742436551744626449529008514320675512227371198357538366248296223448555386577662201656001 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G027082E2LogY ^ 2) * q11EdgeS002G027082E2LogH2)) = N3.frac (244158387573800978353293687612170469689665191819724104935076703853438951202606277043195117710667) (723217360742436551744626449529008514320675512227371198357538366248296223448555386577662201656001) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (723217360742436551744626449529008514320675512227371198357538366248296223448555386577662201656001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (723217360742436551744626449529008514320675512227371198357538366248296223448555386577662201656001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (244158387573800978353293687612170469689665191819724104935076703853438951202606277043195117710667 : Int) * 723217360742436551744626449529008514320675512227371198357538366248296223448555386577662201656001 = (244158387573800978353293687612170469689665191819724104935076703853438951202606277043195117710667 : Int) * 723217360742436551744626449529008514320675512227371198357538366248296223448555386577662201656001 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G027082E2LogY ^ 2) * q11EdgeS002G027082E2LogH2)) = q11EdgeS002G027082E2LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G027082E2LogY ^ 2) 1 4 q11EdgeS002G027082E2LogH2 q11EdgeS002G027082E2LogH1 q11EdgeS002G027082E2LogH2_exact hBridge32
theorem q11EdgeS002G027082E2LogH0_exact : hsum (q11EdgeS002G027082E2LogY ^ 2) 0 6 = q11EdgeS002G027082E2LogH0 := by
  have hBridge1 : q11EdgeS002G027082E2LogY = N3.frac (-139207920775) (960303707001) := rfl
  have hInt2 : (960303707001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (960303707001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (922183209679862456414001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-139207920775 : Int) * (-139207920775 : Int) * (922183209679862456414001 : Int) = (19378845206498676600625 : Int) * 960303707001 * 960303707001 := rfl
  have hBridge6 : (q11EdgeS002G027082E2LogY * q11EdgeS002G027082E2LogY) = N3.frac (19378845206498676600625) (922183209679862456414001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G027082E2LogY ^ 2) = (q11EdgeS002G027082E2LogY * q11EdgeS002G027082E2LogY) := pow_two q11EdgeS002G027082E2LogY
  have hBridge8 : (q11EdgeS002G027082E2LogY ^ 2) = N3.frac (19378845206498676600625) (922183209679862456414001) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G027082E2LogH0 = N3.frac (671670414624320092297646995256628598962952909889424171318477656702321097388510827623830306931426506447564790298103436876) (666938907025659093162357775790939907962741865435980588594762856004134205405383270262844596415780354041963836146242070001) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G027082E2LogH1 = N3.frac (244158387573800978353293687612170469689665191819724104935076703853438951202606277043195117710667) (723217360742436551744626449529008514320675512227371198357538366248296223448555386577662201656001) := rfl
  have hInt19 : (922183209679862456414001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (723217360742436551744626449529008514320675512227371198357538366248296223448555386577662201656001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (666938907025659093162357775790939907962741865435980588594762856004134205405383270262844596415780354041963836146242070001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (19378845206498676600625 : Int) * (244158387573800978353293687612170469689665191819724104935076703853438951202606277043195117710667 : Int) * (666938907025659093162357775790939907962741865435980588594762856004134205405383270262844596415780354041963836146242070001 : Int) = (4731507598660999135289219465688691000211044453443582723714800698186891983127557360985710515646152405600954151861366875 : Int) * 922183209679862456414001 * 723217360742436551744626449529008514320675512227371198357538366248296223448555386577662201656001 := rfl
  have hBridge23 : ((q11EdgeS002G027082E2LogY ^ 2) * q11EdgeS002G027082E2LogH1) = N3.frac (4731507598660999135289219465688691000211044453443582723714800698186891983127557360985710515646152405600954151861366875) (666938907025659093162357775790939907962741865435980588594762856004134205405383270262844596415780354041963836146242070001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (666938907025659093162357775790939907962741865435980588594762856004134205405383270262844596415780354041963836146242070001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (666938907025659093162357775790939907962741865435980588594762856004134205405383270262844596415780354041963836146242070001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 666938907025659093162357775790939907962741865435980588594762856004134205405383270262844596415780354041963836146242070001 + (4731507598660999135289219465688691000211044453443582723714800698186891983127557360985710515646152405600954151861366875 : Int) * 1) * (666938907025659093162357775790939907962741865435980588594762856004134205405383270262844596415780354041963836146242070001 : Int) = (671670414624320092297646995256628598962952909889424171318477656702321097388510827623830306931426506447564790298103436876 : Int) * 1 * 666938907025659093162357775790939907962741865435980588594762856004134205405383270262844596415780354041963836146242070001 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G027082E2LogY ^ 2) * q11EdgeS002G027082E2LogH1)) = N3.frac (671670414624320092297646995256628598962952909889424171318477656702321097388510827623830306931426506447564790298103436876) (666938907025659093162357775790939907962741865435980588594762856004134205405383270262844596415780354041963836146242070001) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (666938907025659093162357775790939907962741865435980588594762856004134205405383270262844596415780354041963836146242070001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (666938907025659093162357775790939907962741865435980588594762856004134205405383270262844596415780354041963836146242070001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (671670414624320092297646995256628598962952909889424171318477656702321097388510827623830306931426506447564790298103436876 : Int) * 666938907025659093162357775790939907962741865435980588594762856004134205405383270262844596415780354041963836146242070001 = (671670414624320092297646995256628598962952909889424171318477656702321097388510827623830306931426506447564790298103436876 : Int) * 666938907025659093162357775790939907962741865435980588594762856004134205405383270262844596415780354041963836146242070001 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G027082E2LogY ^ 2) * q11EdgeS002G027082E2LogH1)) = q11EdgeS002G027082E2LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G027082E2LogY ^ 2) 0 5 q11EdgeS002G027082E2LogH1 q11EdgeS002G027082E2LogH0 q11EdgeS002G027082E2LogH1_exact hBridge32
theorem q11EdgeS002G027082E2LogP0_exact : (q11EdgeS002G027082E2LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G027082E2LogP0 := by
  have hBridge1 : q11EdgeS002G027082E2LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G027082E2LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G027082E2LogP1_exact : (q11EdgeS002G027082E2LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G027082E2LogP1 := by
  have hBridge1 : q11EdgeS002G027082E2LogP1 = N3.frac (19378845206498676600625) (922183209679862456414001) := rfl
  have hBridge2 : q11EdgeS002G027082E2LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G027082E2LogY = N3.frac (-139207920775) (960303707001) := rfl
  have hInt4 : (960303707001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (960303707001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (922183209679862456414001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-139207920775 : Int) * (-139207920775 : Int) * (922183209679862456414001 : Int) = (19378845206498676600625 : Int) * 960303707001 * 960303707001 := rfl
  have hBridge8 : (q11EdgeS002G027082E2LogY * q11EdgeS002G027082E2LogY) = N3.frac (19378845206498676600625) (922183209679862456414001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G027082E2LogY ^ 2) = (q11EdgeS002G027082E2LogY * q11EdgeS002G027082E2LogY) := pow_two q11EdgeS002G027082E2LogY
  have hBridge10 : (q11EdgeS002G027082E2LogY ^ 2) = N3.frac (19378845206498676600625) (922183209679862456414001) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (922183209679862456414001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (922183209679862456414001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (19378845206498676600625 : Int) * (922183209679862456414001 : Int) = (19378845206498676600625 : Int) * 1 * 922183209679862456414001 := rfl
  have hBridge15 : (q11EdgeS002G027082E2LogP0 * (q11EdgeS002G027082E2LogY ^ 2)) = N3.frac (19378845206498676600625) (922183209679862456414001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (922183209679862456414001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (922183209679862456414001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (19378845206498676600625 : Int) * 922183209679862456414001 = (19378845206498676600625 : Int) * 922183209679862456414001 := rfl
  have hBridge19 : (q11EdgeS002G027082E2LogP0 * (q11EdgeS002G027082E2LogY ^ 2)) = q11EdgeS002G027082E2LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G027082E2LogY ^ 2) 0 q11EdgeS002G027082E2LogP0 q11EdgeS002G027082E2LogP1 q11EdgeS002G027082E2LogP0_exact hBridge19
theorem q11EdgeS002G027082E2LogP2_exact : (q11EdgeS002G027082E2LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G027082E2LogP2 := by
  have hBridge1 : q11EdgeS002G027082E2LogP2 = N3.frac (375539641537436735738980994059510905750390625) (850421872215453164931185109059697409464308828001) := rfl
  have hBridge2 : q11EdgeS002G027082E2LogP1 = N3.frac (19378845206498676600625) (922183209679862456414001) := rfl
  have hBridge3 : q11EdgeS002G027082E2LogY = N3.frac (-139207920775) (960303707001) := rfl
  have hInt4 : (960303707001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (960303707001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (922183209679862456414001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-139207920775 : Int) * (-139207920775 : Int) * (922183209679862456414001 : Int) = (19378845206498676600625 : Int) * 960303707001 * 960303707001 := rfl
  have hBridge8 : (q11EdgeS002G027082E2LogY * q11EdgeS002G027082E2LogY) = N3.frac (19378845206498676600625) (922183209679862456414001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G027082E2LogY ^ 2) = (q11EdgeS002G027082E2LogY * q11EdgeS002G027082E2LogY) := pow_two q11EdgeS002G027082E2LogY
  have hBridge10 : (q11EdgeS002G027082E2LogY ^ 2) = N3.frac (19378845206498676600625) (922183209679862456414001) := hBridge9.trans hBridge8
  have hInt11 : (922183209679862456414001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (922183209679862456414001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (850421872215453164931185109059697409464308828001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (19378845206498676600625 : Int) * (19378845206498676600625 : Int) * (850421872215453164931185109059697409464308828001 : Int) = (375539641537436735738980994059510905750390625 : Int) * 922183209679862456414001 * 922183209679862456414001 := rfl
  have hBridge15 : (q11EdgeS002G027082E2LogP1 * (q11EdgeS002G027082E2LogY ^ 2)) = N3.frac (375539641537436735738980994059510905750390625) (850421872215453164931185109059697409464308828001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (850421872215453164931185109059697409464308828001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (850421872215453164931185109059697409464308828001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (375539641537436735738980994059510905750390625 : Int) * 850421872215453164931185109059697409464308828001 = (375539641537436735738980994059510905750390625 : Int) * 850421872215453164931185109059697409464308828001 := rfl
  have hBridge19 : (q11EdgeS002G027082E2LogP1 * (q11EdgeS002G027082E2LogY ^ 2)) = q11EdgeS002G027082E2LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G027082E2LogY ^ 2) 1 q11EdgeS002G027082E2LogP1 q11EdgeS002G027082E2LogP2 q11EdgeS002G027082E2LogP1_exact hBridge19
theorem q11EdgeS002G027082E2LogP3_exact : (q11EdgeS002G027082E2LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G027082E2LogP3 := by
  have hBridge1 : q11EdgeS002G027082E2LogP3 = N3.frac (7277524582257987187745460704109578884024755413338313311640869140625) (784244771701604442058038203427845134599412583724057666571874749557242001) := rfl
  have hBridge2 : q11EdgeS002G027082E2LogP2 = N3.frac (375539641537436735738980994059510905750390625) (850421872215453164931185109059697409464308828001) := rfl
  have hBridge3 : q11EdgeS002G027082E2LogY = N3.frac (-139207920775) (960303707001) := rfl
  have hInt4 : (960303707001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (960303707001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (922183209679862456414001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-139207920775 : Int) * (-139207920775 : Int) * (922183209679862456414001 : Int) = (19378845206498676600625 : Int) * 960303707001 * 960303707001 := rfl
  have hBridge8 : (q11EdgeS002G027082E2LogY * q11EdgeS002G027082E2LogY) = N3.frac (19378845206498676600625) (922183209679862456414001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G027082E2LogY ^ 2) = (q11EdgeS002G027082E2LogY * q11EdgeS002G027082E2LogY) := pow_two q11EdgeS002G027082E2LogY
  have hBridge10 : (q11EdgeS002G027082E2LogY ^ 2) = N3.frac (19378845206498676600625) (922183209679862456414001) := hBridge9.trans hBridge8
  have hInt11 : (850421872215453164931185109059697409464308828001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (922183209679862456414001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (784244771701604442058038203427845134599412583724057666571874749557242001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (375539641537436735738980994059510905750390625 : Int) * (19378845206498676600625 : Int) * (784244771701604442058038203427845134599412583724057666571874749557242001 : Int) = (7277524582257987187745460704109578884024755413338313311640869140625 : Int) * 850421872215453164931185109059697409464308828001 * 922183209679862456414001 := rfl
  have hBridge15 : (q11EdgeS002G027082E2LogP2 * (q11EdgeS002G027082E2LogY ^ 2)) = N3.frac (7277524582257987187745460704109578884024755413338313311640869140625) (784244771701604442058038203427845134599412583724057666571874749557242001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (784244771701604442058038203427845134599412583724057666571874749557242001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (784244771701604442058038203427845134599412583724057666571874749557242001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (7277524582257987187745460704109578884024755413338313311640869140625 : Int) * 784244771701604442058038203427845134599412583724057666571874749557242001 = (7277524582257987187745460704109578884024755413338313311640869140625 : Int) * 784244771701604442058038203427845134599412583724057666571874749557242001 := rfl
  have hBridge19 : (q11EdgeS002G027082E2LogP2 * (q11EdgeS002G027082E2LogY ^ 2)) = q11EdgeS002G027082E2LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G027082E2LogY ^ 2) 2 q11EdgeS002G027082E2LogP2 q11EdgeS002G027082E2LogP3 q11EdgeS002G027082E2LogP2_exact hBridge19
theorem q11EdgeS002G027082E2LogP4_exact : (q11EdgeS002G027082E2LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G027082E2LogP4 := by
  have hBridge1 : q11EdgeS002G027082E2LogP4 = N3.frac (141030022366066478888095829351635007257061845192479467523288257804794375957617340087890625) (723217360742436551744626449529008514320675512227371198357538366248296223448555386577662201656001) := rfl
  have hBridge2 : q11EdgeS002G027082E2LogP3 = N3.frac (7277524582257987187745460704109578884024755413338313311640869140625) (784244771701604442058038203427845134599412583724057666571874749557242001) := rfl
  have hBridge3 : q11EdgeS002G027082E2LogY = N3.frac (-139207920775) (960303707001) := rfl
  have hInt4 : (960303707001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (960303707001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (922183209679862456414001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-139207920775 : Int) * (-139207920775 : Int) * (922183209679862456414001 : Int) = (19378845206498676600625 : Int) * 960303707001 * 960303707001 := rfl
  have hBridge8 : (q11EdgeS002G027082E2LogY * q11EdgeS002G027082E2LogY) = N3.frac (19378845206498676600625) (922183209679862456414001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G027082E2LogY ^ 2) = (q11EdgeS002G027082E2LogY * q11EdgeS002G027082E2LogY) := pow_two q11EdgeS002G027082E2LogY
  have hBridge10 : (q11EdgeS002G027082E2LogY ^ 2) = N3.frac (19378845206498676600625) (922183209679862456414001) := hBridge9.trans hBridge8
  have hInt11 : (784244771701604442058038203427845134599412583724057666571874749557242001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (922183209679862456414001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (723217360742436551744626449529008514320675512227371198357538366248296223448555386577662201656001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7277524582257987187745460704109578884024755413338313311640869140625 : Int) * (19378845206498676600625 : Int) * (723217360742436551744626449529008514320675512227371198357538366248296223448555386577662201656001 : Int) = (141030022366066478888095829351635007257061845192479467523288257804794375957617340087890625 : Int) * 784244771701604442058038203427845134599412583724057666571874749557242001 * 922183209679862456414001 := rfl
  have hBridge15 : (q11EdgeS002G027082E2LogP3 * (q11EdgeS002G027082E2LogY ^ 2)) = N3.frac (141030022366066478888095829351635007257061845192479467523288257804794375957617340087890625) (723217360742436551744626449529008514320675512227371198357538366248296223448555386577662201656001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (723217360742436551744626449529008514320675512227371198357538366248296223448555386577662201656001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (723217360742436551744626449529008514320675512227371198357538366248296223448555386577662201656001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (141030022366066478888095829351635007257061845192479467523288257804794375957617340087890625 : Int) * 723217360742436551744626449529008514320675512227371198357538366248296223448555386577662201656001 = (141030022366066478888095829351635007257061845192479467523288257804794375957617340087890625 : Int) * 723217360742436551744626449529008514320675512227371198357538366248296223448555386577662201656001 := rfl
  have hBridge19 : (q11EdgeS002G027082E2LogP3 * (q11EdgeS002G027082E2LogY ^ 2)) = q11EdgeS002G027082E2LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G027082E2LogY ^ 2) 3 q11EdgeS002G027082E2LogP3 q11EdgeS002G027082E2LogP4 q11EdgeS002G027082E2LogP3_exact hBridge19
theorem q11EdgeS002G027082E2LogP5_exact : (q11EdgeS002G027082E2LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G027082E2LogP5 := by
  have hBridge1 : q11EdgeS002G027082E2LogP5 = N3.frac (2732998972901048533617453824144205106605601591558493682953083007796155052766107934374353701163177585601806640625) (666938907025659093162357775790939907962741865435980588594762856004134205405383270262844596415780354041963836146242070001) := rfl
  have hBridge2 : q11EdgeS002G027082E2LogP4 = N3.frac (141030022366066478888095829351635007257061845192479467523288257804794375957617340087890625) (723217360742436551744626449529008514320675512227371198357538366248296223448555386577662201656001) := rfl
  have hBridge3 : q11EdgeS002G027082E2LogY = N3.frac (-139207920775) (960303707001) := rfl
  have hInt4 : (960303707001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (960303707001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (922183209679862456414001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-139207920775 : Int) * (-139207920775 : Int) * (922183209679862456414001 : Int) = (19378845206498676600625 : Int) * 960303707001 * 960303707001 := rfl
  have hBridge8 : (q11EdgeS002G027082E2LogY * q11EdgeS002G027082E2LogY) = N3.frac (19378845206498676600625) (922183209679862456414001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G027082E2LogY ^ 2) = (q11EdgeS002G027082E2LogY * q11EdgeS002G027082E2LogY) := pow_two q11EdgeS002G027082E2LogY
  have hBridge10 : (q11EdgeS002G027082E2LogY ^ 2) = N3.frac (19378845206498676600625) (922183209679862456414001) := hBridge9.trans hBridge8
  have hInt11 : (723217360742436551744626449529008514320675512227371198357538366248296223448555386577662201656001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (922183209679862456414001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (666938907025659093162357775790939907962741865435980588594762856004134205405383270262844596415780354041963836146242070001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (141030022366066478888095829351635007257061845192479467523288257804794375957617340087890625 : Int) * (19378845206498676600625 : Int) * (666938907025659093162357775790939907962741865435980588594762856004134205405383270262844596415780354041963836146242070001 : Int) = (2732998972901048533617453824144205106605601591558493682953083007796155052766107934374353701163177585601806640625 : Int) * 723217360742436551744626449529008514320675512227371198357538366248296223448555386577662201656001 * 922183209679862456414001 := rfl
  have hBridge15 : (q11EdgeS002G027082E2LogP4 * (q11EdgeS002G027082E2LogY ^ 2)) = N3.frac (2732998972901048533617453824144205106605601591558493682953083007796155052766107934374353701163177585601806640625) (666938907025659093162357775790939907962741865435980588594762856004134205405383270262844596415780354041963836146242070001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (666938907025659093162357775790939907962741865435980588594762856004134205405383270262844596415780354041963836146242070001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (666938907025659093162357775790939907962741865435980588594762856004134205405383270262844596415780354041963836146242070001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2732998972901048533617453824144205106605601591558493682953083007796155052766107934374353701163177585601806640625 : Int) * 666938907025659093162357775790939907962741865435980588594762856004134205405383270262844596415780354041963836146242070001 = (2732998972901048533617453824144205106605601591558493682953083007796155052766107934374353701163177585601806640625 : Int) * 666938907025659093162357775790939907962741865435980588594762856004134205405383270262844596415780354041963836146242070001 := rfl
  have hBridge19 : (q11EdgeS002G027082E2LogP4 * (q11EdgeS002G027082E2LogY ^ 2)) = q11EdgeS002G027082E2LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G027082E2LogY ^ 2) 4 q11EdgeS002G027082E2LogP4 q11EdgeS002G027082E2LogP5 q11EdgeS002G027082E2LogP4_exact hBridge19
theorem q11EdgeS002G027082E2LogP6_exact : (q11EdgeS002G027082E2LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G027082E2LogP6 := by
  have hBridge1 : q11EdgeS002G027082E2LogP6 = N3.frac (52962364045369290925383836255185789090016820087674132510738115894211159915220404757987827039060043868343665749425849974155426025390625) (615039861941301671481026672228614731879480975817587317217837579906619862486766934234984214305257597267223485495540248463617592218784145678484001) := rfl
  have hBridge2 : q11EdgeS002G027082E2LogP5 = N3.frac (2732998972901048533617453824144205106605601591558493682953083007796155052766107934374353701163177585601806640625) (666938907025659093162357775790939907962741865435980588594762856004134205405383270262844596415780354041963836146242070001) := rfl
  have hBridge3 : q11EdgeS002G027082E2LogY = N3.frac (-139207920775) (960303707001) := rfl
  have hInt4 : (960303707001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (960303707001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (922183209679862456414001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-139207920775 : Int) * (-139207920775 : Int) * (922183209679862456414001 : Int) = (19378845206498676600625 : Int) * 960303707001 * 960303707001 := rfl
  have hBridge8 : (q11EdgeS002G027082E2LogY * q11EdgeS002G027082E2LogY) = N3.frac (19378845206498676600625) (922183209679862456414001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G027082E2LogY ^ 2) = (q11EdgeS002G027082E2LogY * q11EdgeS002G027082E2LogY) := pow_two q11EdgeS002G027082E2LogY
  have hBridge10 : (q11EdgeS002G027082E2LogY ^ 2) = N3.frac (19378845206498676600625) (922183209679862456414001) := hBridge9.trans hBridge8
  have hInt11 : (666938907025659093162357775790939907962741865435980588594762856004134205405383270262844596415780354041963836146242070001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (922183209679862456414001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (615039861941301671481026672228614731879480975817587317217837579906619862486766934234984214305257597267223485495540248463617592218784145678484001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2732998972901048533617453824144205106605601591558493682953083007796155052766107934374353701163177585601806640625 : Int) * (19378845206498676600625 : Int) * (615039861941301671481026672228614731879480975817587317217837579906619862486766934234984214305257597267223485495540248463617592218784145678484001 : Int) = (52962364045369290925383836255185789090016820087674132510738115894211159915220404757987827039060043868343665749425849974155426025390625 : Int) * 666938907025659093162357775790939907962741865435980588594762856004134205405383270262844596415780354041963836146242070001 * 922183209679862456414001 := rfl
  have hBridge15 : (q11EdgeS002G027082E2LogP5 * (q11EdgeS002G027082E2LogY ^ 2)) = N3.frac (52962364045369290925383836255185789090016820087674132510738115894211159915220404757987827039060043868343665749425849974155426025390625) (615039861941301671481026672228614731879480975817587317217837579906619862486766934234984214305257597267223485495540248463617592218784145678484001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (615039861941301671481026672228614731879480975817587317217837579906619862486766934234984214305257597267223485495540248463617592218784145678484001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (615039861941301671481026672228614731879480975817587317217837579906619862486766934234984214305257597267223485495540248463617592218784145678484001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (52962364045369290925383836255185789090016820087674132510738115894211159915220404757987827039060043868343665749425849974155426025390625 : Int) * 615039861941301671481026672228614731879480975817587317217837579906619862486766934234984214305257597267223485495540248463617592218784145678484001 = (52962364045369290925383836255185789090016820087674132510738115894211159915220404757987827039060043868343665749425849974155426025390625 : Int) * 615039861941301671481026672228614731879480975817587317217837579906619862486766934234984214305257597267223485495540248463617592218784145678484001 := rfl
  have hBridge19 : (q11EdgeS002G027082E2LogP5 * (q11EdgeS002G027082E2LogY ^ 2)) = q11EdgeS002G027082E2LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G027082E2LogY ^ 2) 5 q11EdgeS002G027082E2LogP5 q11EdgeS002G027082E2LogP6 q11EdgeS002G027082E2LogP5_exact hBridge19
def q11EdgeS002G027082E2LogPositive : QI := ⟨((-461320986941 : Rat) / 274877906944), ((-922641973853 : Rat) / 549755813888)⟩
theorem q11EdgeS002G027082E2LogPositive_exact : logPos q11EdgeS002G027082E2LogArgument q11EdgeS002G027082E2LogK = q11EdgeS002G027082E2LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G027082E2LogArgument q11EdgeS002G027082E2LogK q11EdgeS002G027082E2LogDown q11EdgeS002G027082E2LogUp q11EdgeS002G027082E2LogY q11EdgeS002G027082E2LogH0 q11EdgeS002G027082E2LogP6 q11EdgeS002G027082E2LogPositive
    q11EdgeS002G027082E2LogDown_exact q11EdgeS002G027082E2LogUp_exact q11EdgeS002G027082E2LogY_exact q11EdgeS002G027082E2LogH0_exact q11EdgeS002G027082E2LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G027082E2LogDown = N3.frac (410547893113) (549755813888) := rfl
  have hBridge5 : q11EdgeS002G027082E2LogUp = N3.frac (821095786227) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G027082E2LogY = N3.frac (-139207920775) (960303707001) := rfl
  have hBridge7 : q11EdgeS002G027082E2LogH0 = N3.frac (671670414624320092297646995256628598962952909889424171318477656702321097388510827623830306931426506447564790298103436876) (666938907025659093162357775790939907962741865435980588594762856004134205405383270262844596415780354041963836146242070001) := rfl
  have hBridge8 : q11EdgeS002G027082E2LogP6 = N3.frac (52962364045369290925383836255185789090016820087674132510738115894211159915220404757987827039060043868343665749425849974155426025390625) (615039861941301671481026672228614731879480975817587317217837579906619862486766934234984214305257597267223485495540248463617592218784145678484001) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (410547893113 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 410547893112 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G027082E2LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (960303707001 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 960303707000 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-139207920775 : Int) * 1 < (0 : Int) * 960303707001 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 139207920774 rfl
  have hBridge16 : q11EdgeS002G027082E2LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS002G027082E2LogY) = N3.frac (139207920775) (960303707001) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-139207920775) (960303707001))
  have hInt18 : (960303707001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (666938907025659093162357775790939907962741865435980588594762856004134205405383270262844596415780354041963836146242070001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (640463904759935710189096184045476808406650771170230072273028671995272047632293126394597913573255631880686085765218817777460035777001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-139207920775 : Int) * (671670414624320092297646995256628598962952909889424171318477656702321097388510827623830306931426506447564790298103436876 : Int) * (640463904759935710189096184045476808406650771170230072273028671995272047632293126394597913573255631880686085765218817777460035777001 : Int) = (-93501841865933752796811530634601554798033995839942674051272664927824363083870874687087850869353954467287626019497871873389421498900 : Int) * 960303707001 * 666938907025659093162357775790939907962741865435980588594762856004134205405383270262844596415780354041963836146242070001 := rfl
  have hBridge22 : (q11EdgeS002G027082E2LogY * q11EdgeS002G027082E2LogH0) = N3.frac (-93501841865933752796811530634601554798033995839942674051272664927824363083870874687087850869353954467287626019497871873389421498900) (640463904759935710189096184045476808406650771170230072273028671995272047632293126394597913573255631880686085765218817777460035777001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (640463904759935710189096184045476808406650771170230072273028671995272047632293126394597913573255631880686085765218817777460035777001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (640463904759935710189096184045476808406650771170230072273028671995272047632293126394597913573255631880686085765218817777460035777001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-93501841865933752796811530634601554798033995839942674051272664927824363083870874687087850869353954467287626019497871873389421498900 : Int) * (640463904759935710189096184045476808406650771170230072273028671995272047632293126394597913573255631880686085765218817777460035777001 : Int) = (-187003683731867505593623061269203109596067991679885348102545329855648726167741749374175701738707908934575252038995743746778842997800 : Int) * 1 * 640463904759935710189096184045476808406650771170230072273028671995272047632293126394597913573255631880686085765218817777460035777001 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS002G027082E2LogY * q11EdgeS002G027082E2LogH0)) = N3.frac (-187003683731867505593623061269203109596067991679885348102545329855648726167741749374175701738707908934575252038995743746778842997800) (640463904759935710189096184045476808406650771170230072273028671995272047632293126394597913573255631880686085765218817777460035777001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (960303707001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (615039861941301671481026672228614731879480975817587317217837579906619862486766934234984214305257597267223485495540248463617592218784145678484001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (590625059375615251390467395178493705170905273045485937496291941825453605365779145253367317018056284459933040316095256052808568686576387720095000446170191001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (139207920775 : Int) * (52962364045369290925383836255185789090016820087674132510738115894211159915220404757987827039060043868343665749425849974155426025390625 : Int) * (590625059375615251390467395178493705170905273045485937496291941825453605365779145253367317018056284459933040316095256052808568686576387720095000446170191001 : Int) = (7372780578084476756758759513877476010548920834182369192571683474174115430598857822213402474867873417292409552119154724939264343678951263427734375 : Int) * 960303707001 * 615039861941301671481026672228614731879480975817587317217837579906619862486766934234984214305257597267223485495540248463617592218784145678484001 := rfl
  have hBridge32 : ((-q11EdgeS002G027082E2LogY) * q11EdgeS002G027082E2LogP6) = N3.frac (7372780578084476756758759513877476010548920834182369192571683474174115430598857822213402474867873417292409552119154724939264343678951263427734375) (590625059375615251390467395178493705170905273045485937496291941825453605365779145253367317018056284459933040316095256052808568686576387720095000446170191001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (960303707001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (960303707001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (922183209679862456414001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-139207920775 : Int) * (-139207920775 : Int) * (922183209679862456414001 : Int) = (19378845206498676600625 : Int) * 960303707001 * 960303707001 := rfl
  have hBridge37 : (q11EdgeS002G027082E2LogY * q11EdgeS002G027082E2LogY) = N3.frac (19378845206498676600625) (922183209679862456414001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS002G027082E2LogY ^ 2) = (q11EdgeS002G027082E2LogY * q11EdgeS002G027082E2LogY) := pow_two q11EdgeS002G027082E2LogY
  have hBridge39 : (q11EdgeS002G027082E2LogY ^ 2) = N3.frac (19378845206498676600625) (922183209679862456414001) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (922183209679862456414001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (922183209679862456414001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 922183209679862456414001 - (19378845206498676600625 : Int) * 1) * (922183209679862456414001 : Int) = (902804364473363779813376 : Int) * 1 * 922183209679862456414001 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS002G027082E2LogY ^ 2)) = N3.frac (902804364473363779813376) (922183209679862456414001) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (590625059375615251390467395178493705170905273045485937496291941825453605365779145253367317018056284459933040316095256052808568686576387720095000446170191001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (922183209679862456414001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (578213608504922746309352524742180479575328910514854018421098021536417219185830517549363256160065585678345077333552643611538713175494118317799728706932965376 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (902804364473363779813376 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (7372780578084476756758759513877476010548920834182369192571683474174115430598857822213402474867873417292409552119154724939264343678951263427734375 : Int) * 922183209679862456414001 * (578213608504922746309352524742180479575328910514854018421098021536417219185830517549363256160065585678345077333552643611538713175494118317799728706932965376 : Int) = (7372780578084476756758759513877476010548920834182369192571683474174115430598857822213402474867873417292409552119154724939264343678951263427734375 : Int) * 590625059375615251390467395178493705170905273045485937496291941825453605365779145253367317018056284459933040316095256052808568686576387720095000446170191001 * (902804364473363779813376 : Int) := rfl
  have hBridge50 : (((-q11EdgeS002G027082E2LogY) * q11EdgeS002G027082E2LogP6) / ((1 : Rat) - (q11EdgeS002G027082E2LogY ^ 2))) = N3.frac (7372780578084476756758759513877476010548920834182369192571683474174115430598857822213402474867873417292409552119154724939264343678951263427734375) (578213608504922746309352524742180479575328910514854018421098021536417219185830517549363256160065585678345077333552643611538713175494118317799728706932965376) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (578213608504922746309352524742180479575328910514854018421098021536417219185830517549363256160065585678345077333552643611538713175494118317799728706932965376 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (289106804252461373154676262371090239787664455257427009210549010768208609592915258774681628080032792839172538666776321805769356587747059158899864353466482688 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (7372780578084476756758759513877476010548920834182369192571683474174115430598857822213402474867873417292409552119154724939264343678951263427734375 : Int) * (289106804252461373154676262371090239787664455257427009210549010768208609592915258774681628080032792839172538666776321805769356587747059158899864353466482688 : Int) = (7372780578084476756758759513877476010548920834182369192571683474174115430598857822213402474867873417292409552119154724939264343678951263427734375 : Int) * 1 * 578213608504922746309352524742180479575328910514854018421098021536417219185830517549363256160065585678345077333552643611538713175494118317799728706932965376 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS002G027082E2LogY) * q11EdgeS002G027082E2LogP6) / ((1 : Rat) - (q11EdgeS002G027082E2LogY ^ 2)))) = N3.frac (7372780578084476756758759513877476010548920834182369192571683474174115430598857822213402474867873417292409552119154724939264343678951263427734375) (289106804252461373154676262371090239787664455257427009210549010768208609592915258774681628080032792839172538666776321805769356587747059158899864353466482688) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (-2 : Rat) = N3.frac (-2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (-2 : Int)
  have hBridge61 : (q11EdgeS002G027082E2LogK : Rat) = (-2 : Rat) := by simp only [q11EdgeS002G027082E2LogK, Int.cast_ofNat, Int.cast_neg]
  have hBridge62 : (q11EdgeS002G027082E2LogK : Rat) = N3.frac (-2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (-2 : Int) * 1 < (0 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1 rfl
  have hBridge66 : (q11EdgeS002G027082E2LogK : Rat) < (0 : Rat) := by simpa only [hBridge62, hBridge1] using N3.lt hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((821095786227 : Int) * 549755813888 - (410547893113 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge71 : (q11EdgeS002G027082E2LogUp - q11EdgeS002G027082E2LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (821095786226 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (410547893113 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 549755813888 * (821095786226 : Int) = (1 : Int) * 1099511627776 * (410547893113 : Int) := rfl
  have hBridge77 : ((q11EdgeS002G027082E2LogUp - q11EdgeS002G027082E2LogDown) / q11EdgeS002G027082E2LogDown) = N3.frac (1) (821095786226) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (640463904759935710189096184045476808406650771170230072273028671995272047632293126394597913573255631880686085765218817777460035777001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (289106804252461373154676262371090239787664455257427009210549010768208609592915258774681628080032792839172538666776321805769356587747059158899864353466482688 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (289106804252461373154676262371090239787664455257427009210549010768208609592915258774681628080032792839172538666776321805769356587747059158899864353466482688 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-187003683731867505593623061269203109596067991679885348102545329855648726167741749374175701738707908934575252038995743746778842997800 : Int) * 289106804252461373154676262371090239787664455257427009210549010768208609592915258774681628080032792839172538666776321805769356587747059158899864353466482688 - (7372780578084476756758759513877476010548920834182369192571683474174115430598857822213402474867873417292409552119154724939264343678951263427734375 : Int) * 640463904759935710189096184045476808406650771170230072273028671995272047632293126394597913573255631880686085765218817777460035777001) * (289106804252461373154676262371090239787664455257427009210549010768208609592915258774681628080032792839172538666776321805769356587747059158899864353466482688 : Int) = (-84413870930236060823114098616292989993556341755129640754172133575906144370576896976582184376069250590583028394835881969440760339262132675512093707617020775 : Int) * 640463904759935710189096184045476808406650771170230072273028671995272047632293126394597913573255631880686085765218817777460035777001 * 289106804252461373154676262371090239787664455257427009210549010768208609592915258774681628080032792839172538666776321805769356587747059158899864353466482688 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS002G027082E2LogY * q11EdgeS002G027082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS002G027082E2LogY) * q11EdgeS002G027082E2LogP6) / ((1 : Rat) - (q11EdgeS002G027082E2LogY ^ 2))))) = N3.frac (-84413870930236060823114098616292989993556341755129640754172133575906144370576896976582184376069250590583028394835881969440760339262132675512093707617020775) (289106804252461373154676262371090239787664455257427009210549010768208609592915258774681628080032792839172538666776321805769356587747059158899864353466482688) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (-2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (-346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS002G027082E2LogK : Rat) * L2.hi) = N3.frac (-346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (289106804252461373154676262371090239787664455257427009210549010768208609592915258774681628080032792839172538666776321805769356587747059158899864353466482688 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (137856866956930815293634539781136627096016147259438995938562875160316757961709622752514661827103039187990445454967652228245428365586785869073803116544000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-84413870930236060823114098616292989993556341755129640754172133575906144370576896976582184376069250590583028394835881969440760339262132675512093707617020775 : Int) * 250000000000000000000 + (-346573590279972654709 : Int) * 289106804252461373154676262371090239787664455257427009210549010768208609592915258774681628080032792839172538666776321805769356587747059158899864353466482688) * (137856866956930815293634539781136627096016147259438995938562875160316757961709622752514661827103039187990445454967652228245428365586785869073803116544000000000000000000000 : Int) = (-231361867631347311243669744646831671465035878640546907316105388039281564064595214713104644474755109538080322610523290643709711197824312037572349015279828511320150384544659 : Int) * 289106804252461373154676262371090239787664455257427009210549010768208609592915258774681628080032792839172538666776321805769356587747059158899864353466482688 * 250000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS002G027082E2LogY * q11EdgeS002G027082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS002G027082E2LogY) * q11EdgeS002G027082E2LogP6) / ((1 : Rat) - (q11EdgeS002G027082E2LogY ^ 2))))) + ((q11EdgeS002G027082E2LogK : Rat) * L2.hi)) = N3.frac (-231361867631347311243669744646831671465035878640546907316105388039281564064595214713104644474755109538080322610523290643709711197824312037572349015279828511320150384544659) (137856866956930815293634539781136627096016147259438995938562875160316757961709622752514661827103039187990445454967652228245428365586785869073803116544000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (640463904759935710189096184045476808406650771170230072273028671995272047632293126394597913573255631880686085765218817777460035777001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (289106804252461373154676262371090239787664455257427009210549010768208609592915258774681628080032792839172538666776321805769356587747059158899864353466482688 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (96368934750820457718225420790363413262554818419142336403516336922736203197638419591560542693344264279724179555592107268589785529249019719633288117822160896 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-187003683731867505593623061269203109596067991679885348102545329855648726167741749374175701738707908934575252038995743746778842997800 : Int) * 289106804252461373154676262371090239787664455257427009210549010768208609592915258774681628080032792839172538666776321805769356587747059158899864353466482688 + (7372780578084476756758759513877476010548920834182369192571683474174115430598857822213402474867873417292409552119154724939264343678951263427734375 : Int) * 640463904759935710189096184045476808406650771170230072273028671995272047632293126394597913573255631880686085765218817777460035777001) * (96368934750820457718225420790363413262554818419142336403516336922736203197638419591560542693344264279724179555592107268589785529249019719633288117822160896 : Int) = (-28137956971830166555648381700925156988600463244677266361935798396920925807409555371794822910547481880282427186750354288400816963127867996051397060253850675 : Int) * 640463904759935710189096184045476808406650771170230072273028671995272047632293126394597913573255631880686085765218817777460035777001 * 289106804252461373154676262371090239787664455257427009210549010768208609592915258774681628080032792839172538666776321805769356587747059158899864353466482688 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS002G027082E2LogY * q11EdgeS002G027082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS002G027082E2LogY) * q11EdgeS002G027082E2LogP6) / ((1 : Rat) - (q11EdgeS002G027082E2LogY ^ 2))))) = N3.frac (-28137956971830166555648381700925156988600463244677266361935798396920925807409555371794822910547481880282427186750354288400816963127867996051397060253850675) (96368934750820457718225420790363413262554818419142336403516336922736203197638419591560542693344264279724179555592107268589785529249019719633288117822160896) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (96368934750820457718225420790363413262554818419142336403516336922736203197638419591560542693344264279724179555592107268589785529249019719633288117822160896 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (821095786226 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (96368934750820457718225420790363413262554818419142336403516336922736203197638419591560542693344264279724179555592107268589785529249019719633288117822160896 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-28137956971830166555648381700925156988600463244677266361935798396920925807409555371794822910547481880282427186750354288400816963127867996051397060253850675 : Int) * 821095786226 + (1 : Int) * 96368934750820457718225420790363413262554818419142336403516336922736203197638419591560542693344264279724179555592107268589785529249019719633288117822160896) * (96368934750820457718225420790363413262554818419142336403516336922736203197638419591560542693344264279724179555592107268589785529249019719633288117822160896 : Int) = (-28137956971712800303905986709721969699586117863607057383543507503728035160835048512650133706863198469941436576012205522004918682311314427641404132511587379 : Int) * 96368934750820457718225420790363413262554818419142336403516336922736203197638419591560542693344264279724179555592107268589785529249019719633288117822160896 * 821095786226 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS002G027082E2LogY * q11EdgeS002G027082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS002G027082E2LogY) * q11EdgeS002G027082E2LogP6) / ((1 : Rat) - (q11EdgeS002G027082E2LogY ^ 2))))) + ((q11EdgeS002G027082E2LogUp - q11EdgeS002G027082E2LogDown) / q11EdgeS002G027082E2LogDown)) = N3.frac (-28137956971712800303905986709721969699586117863607057383543507503728035160835048512650133706863198469941436576012205522004918682311314427641404132511587379) (96368934750820457718225420790363413262554818419142336403516336922736203197638419591560542693344264279724179555592107268589785529249019719633288117822160896) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (-2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (-693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS002G027082E2LogK : Rat) * L2.lo) = N3.frac (-693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (96368934750820457718225420790363413262554818419142336403516336922736203197638419591560542693344264279724179555592107268589785529249019719633288117822160896 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (45952288985643605097878179927045542365338715753146331979520958386772252653903207584171553942367679729330148484989217409415142788528928623024601038848000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-28137956971712800303905986709721969699586117863607057383543507503728035160835048512650133706863198469941436576012205522004918682311314427641404132511587379 : Int) * 500000000000000000000 + (-693147180559945309417 : Int) * 96368934750820457718225420790363413262554818419142336403516336922736203197638419591560542693344264279724179555592107268589785529249019719633288117822160896) * (45952288985643605097878179927045542365338715753146331979520958386772252653903207584171553942367679729330148484989217409415142788528928623024601038848000000000000000000000 : Int) = (-77120622541382728665242217418346457455179783864614101837264395834941628413947603585854948503948234205197674878493119721560916723931298192663114366346100197768891062822607 : Int) * 96368934750820457718225420790363413262554818419142336403516336922736203197638419591560542693344264279724179555592107268589785529249019719633288117822160896 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS002G027082E2LogY * q11EdgeS002G027082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS002G027082E2LogY) * q11EdgeS002G027082E2LogP6) / ((1 : Rat) - (q11EdgeS002G027082E2LogY ^ 2))))) + ((q11EdgeS002G027082E2LogUp - q11EdgeS002G027082E2LogDown) / q11EdgeS002G027082E2LogDown)) + ((q11EdgeS002G027082E2LogK : Rat) * L2.lo)) = N3.frac (-77120622541382728665242217418346457455179783864614101837264395834941628413947603585854948503948234205197674878493119721560916723931298192663114366346100197768891062822607) (45952288985643605097878179927045542365338715753146331979520958386772252653903207584171553942367679729330148484989217409415142788528928623024601038848000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (137856866956930815293634539781136627096016147259438995938562875160316757961709622752514661827103039187990445454967652228245428365586785869073803116544000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (-1845283947764 : Int) * 137856866956930815293634539781136627096016147259438995938562875160316757961709622752514661827103039187990445454967652228245428365586785869073803116544000000000000000000000 ≤ (-231361867631347311243669744646831671465035878640546907316105388039281564064595214713104644474755109538080322610523290643709711197824312037572349015279828511320150384544659 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 23692536532822514800946453199757697677039879426026096725007990058899283641498649544374337229527155323939425830139827196586392738112316011283957587862608020189630343151616 rfl
  have hInt115 : (-231361867631347311243669744646831671465035878640546907316105388039281564064595214713104644474755109538080322610523290643709711197824312037572349015279828511320150384544659 : Int) * 1099511627776 < ((-1845283947764 : Int)+1) * 137856866956930815293634539781136627096016147259438995938562875160316757961709622752514661827103039187990445454967652228245428365586785869073803116544000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 114164330424108300492688086581378929418976267833412899213554885101417474320210973208140324597575883864051019624827825031659035627474469857789845528681391979810369656848383 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS002G027082E2LogY * q11EdgeS002G027082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS002G027082E2LogY) * q11EdgeS002G027082E2LogP6) / ((1 : Rat) - (q11EdgeS002G027082E2LogY ^ 2))))) + ((q11EdgeS002G027082E2LogK : Rat) * L2.hi))) = N3.frac (-1845283947764) 1099511627776 := root129_rdn_cert (-1845283947764 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (45952288985643605097878179927045542365338715753146331979520958386772252653903207584171553942367679729330148484989217409415142788528928623024601038848000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((-1845283947706 : Int)-1) * 45952288985643605097878179927045542365338715753146331979520958386772252653903207584171553942367679729330148484989217409415142788528928623024601038848000000000000000000000 < (-77120622541382728665242217418346457455179783864614101837264395834941628413947603585854948503948234205197674878493119721560916723931298192663114366346100197768891062822607 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 27124346638991718192829870221285129461702064042405851321308071360055712532238547704152259626400525610995253504174924169270794858195682209279285683067064061496700298067967 rfl
  have hInt119 : (-77120622541382728665242217418346457455179783864614101837264395834941628413947603585854948503948234205197674878493119721560916723931298192663114366346100197768891062822607 : Int) * 1099511627776 ≤ (-1845283947706 : Int) * 45952288985643605097878179927045542365338715753146331979520958386772252653903207584171553942367679729330148484989217409415142788528928623024601038848000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 18827942346651886905048309705760412903636651710740480658212887026716540121664659880019294315967154118334894980814293240144347930333246413745315355780935938503299701932032 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS002G027082E2LogY * q11EdgeS002G027082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS002G027082E2LogY) * q11EdgeS002G027082E2LogP6) / ((1 : Rat) - (q11EdgeS002G027082E2LogY ^ 2))))) + ((q11EdgeS002G027082E2LogUp - q11EdgeS002G027082E2LogDown) / q11EdgeS002G027082E2LogDown)) + ((q11EdgeS002G027082E2LogK : Rat) * L2.lo))) = N3.frac (-1845283947706) 1099511627776 := root129_rup_cert (-1845283947706 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS002G027082E2LogPositive.lo = N3.frac (-461320986941) (274877906944) := rfl
  have hBridge122 : q11EdgeS002G027082E2LogPositive.hi = N3.frac (-922641973853) (549755813888) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (-1845283947764 : Int) * 274877906944 = (-461320986941 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS002G027082E2LogY * q11EdgeS002G027082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS002G027082E2LogY) * q11EdgeS002G027082E2LogP6) / ((1 : Rat) - (q11EdgeS002G027082E2LogY ^ 2))))) + ((q11EdgeS002G027082E2LogK : Rat) * L2.hi))) = q11EdgeS002G027082E2LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (-1845283947706 : Int) * 549755813888 = (-922641973853 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS002G027082E2LogY * q11EdgeS002G027082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS002G027082E2LogY) * q11EdgeS002G027082E2LogP6) / ((1 : Rat) - (q11EdgeS002G027082E2LogY ^ 2))))) + ((q11EdgeS002G027082E2LogUp - q11EdgeS002G027082E2LogDown) / q11EdgeS002G027082E2LogDown)) + ((q11EdgeS002G027082E2LogK : Rat) * L2.lo))) = q11EdgeS002G027082E2LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_neg (not_le_of_gt hBridge66), abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS002G027082E2LogValue : QI := ⟨((-461320986941 : Rat) / 274877906944), ((-922641973853 : Rat) / 549755813888)⟩
theorem q11EdgeS002G027082E2LogValue_exact : logI q11EdgeS002G027082E2LogArgument = q11EdgeS002G027082E2LogValue := by
  refine q11LogI082_exact q11EdgeS002G027082E2LogArgument q11EdgeS002G027082E2LogK q11EdgeS002G027082E2LogPositive q11EdgeS002G027082E2LogValue q11EdgeS002G027082E2LogK_exact q11EdgeS002G027082E2LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G027082E2LogArgument = N3.frac (4731355675394396956026086826258593886951121) (25342624660862329788976982382332178025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25342624660862329788976982382332178025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25342624660862329788976982382332178024999999 rfl
  have hInt7 : (0 : Int) * 25342624660862329788976982382332178025000000 < (4731355675394396956026086826258593886951121 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4731355675394396956026086826258593886951120 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G027082E2LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G027082E2LogPositive.lo = N3.frac (-461320986941) (274877906944) := rfl
  have hBridge10 : q11EdgeS002G027082E2LogPositive.hi = N3.frac (-922641973853) (549755813888) := rfl
  have hBridge11 : q11EdgeS002G027082E2LogValue.lo = N3.frac (-461320986941) (274877906944) := rfl
  have hBridge12 : q11EdgeS002G027082E2LogValue.hi = N3.frac (-922641973853) (549755813888) := rfl
  have hInt13 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (-461320986941 : Int) * 274877906944 = (-461320986941 : Int) * 274877906944 := rfl
  have hBridge16 : q11EdgeS002G027082E2LogPositive.lo = q11EdgeS002G027082E2LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (-922641973853 : Int) * 549755813888 = (-922641973853 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS002G027082E2LogPositive.hi = q11EdgeS002G027082E2LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G027082E2AtanMagnitude : Rat := ((1958579545964160604489 : Rat) / 946214477550000000000)
def q11EdgeS002G027082E2AtanReduced : Rat := ((946214477550000000000 : Rat) / 1958579545964160604489)
def q11EdgeS002G027082E2AtanRatio : Rat := ((-66150590864160604489 : Rat) / 4863373569478321208978)
def q11EdgeS002G027082E2AtanDown : Rat := ((-14955327367 : Rat) / 1099511627776)
def q11EdgeS002G027082E2AtanUp : Rat := ((-7477663683 : Rat) / 549755813888)
def q11EdgeS002G027082E2AtanIndex : Nat := 2
theorem q11EdgeS002G027082E2AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G027082E2AtanArgument = q11EdgeS002G027082E2AtanMagnitude := by
  have hBridge1 : q11EdgeS002G027082E2AtanArgument = N3.frac (1958579545964160604489) (946214477550000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (946214477550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 946214477549999999999 rfl
  have hInt5 : (0 : Int) * 946214477550000000000 ≤ (1958579545964160604489 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1958579545964160604489 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G027082E2AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G027082E2AtanMagnitude = N3.frac (1958579545964160604489) (946214477550000000000) := rfl
  have hInt8 : (946214477550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (946214477550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1958579545964160604489 : Int) * 946214477550000000000 = (1958579545964160604489 : Int) * 946214477550000000000 := rfl
  have hBridge11 : q11EdgeS002G027082E2AtanArgument = q11EdgeS002G027082E2AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G027082E2AtanReduced_exact : q11AtanPArg082 q11EdgeS002G027082E2AtanMagnitude = q11EdgeS002G027082E2AtanReduced := by
  have hBridge1 : q11EdgeS002G027082E2AtanMagnitude = N3.frac (1958579545964160604489) (946214477550000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (946214477550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 946214477549999999999 rfl
  have hInt5 : (1 : Int) * 946214477550000000000 < (1958579545964160604489 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1012365068414160604488 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G027082E2AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (946214477550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1958579545964160604489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1958579545964160604489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 946214477550000000000 * (1958579545964160604489 : Int) = (946214477550000000000 : Int) * 1 * (1958579545964160604489 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G027082E2AtanMagnitude) = N3.frac (946214477550000000000) (1958579545964160604489) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G027082E2AtanReduced = N3.frac (946214477550000000000) (1958579545964160604489) := rfl
  have hInt14 : (1958579545964160604489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1958579545964160604489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (946214477550000000000 : Int) * 1958579545964160604489 = (946214477550000000000 : Int) * 1958579545964160604489 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G027082E2AtanMagnitude) = q11EdgeS002G027082E2AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G027082E2AtanIndex_exact : atIdx q11EdgeS002G027082E2AtanReduced = q11EdgeS002G027082E2AtanIndex := by
  have hBridge1 : q11EdgeS002G027082E2AtanReduced = N3.frac (946214477550000000000) (1958579545964160604489) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (1958579545964160604489 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1958579545964160604488 rfl
  have hInt12 : (1 : Int) * 1958579545964160604489 ≤ (946214477550000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5611136274435839395511 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS002G027082E2AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt23 : 0 < (1958579545964160604489 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1958579545964160604488 rfl
  have hInt24 : (3 : Int) * 1958579545964160604489 ≤ (946214477550000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1693977182507518186533 rfl
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS002G027082E2AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := rfl
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (1958579545964160604489 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1958579545964160604488 rfl
  have hInt35 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt36 : (946214477550000000000 : Int) * 8 < (5 : Int) * 1958579545964160604489 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2223181909420803022444 rfl
  have hBridge37 : q11EdgeS002G027082E2AtanReduced < ((5 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge33] using N3.lt hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_pos hBridge37, q11EdgeS002G027082E2AtanIndex]
theorem q11EdgeS002G027082E2AtanRatio_exact : (q11EdgeS002G027082E2AtanReduced - (q11EdgeS002G027082E2AtanIndex : Rat) / 4) / (1 + q11EdgeS002G027082E2AtanReduced * ((q11EdgeS002G027082E2AtanIndex : Rat) / 4)) = q11EdgeS002G027082E2AtanRatio := by
  have hBridge1 : q11EdgeS002G027082E2AtanReduced = N3.frac (946214477550000000000) (1958579545964160604489) := rfl
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge3 : (q11EdgeS002G027082E2AtanIndex : Rat) = (2 : Rat) := by simp only [q11EdgeS002G027082E2AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS002G027082E2AtanIndex : Rat) = N3.frac (2) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2 : Int) * 1 * (2 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G027082E2AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (2) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (1958579545964160604489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3917159091928321208978 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((946214477550000000000 : Int) * 2 - (1 : Int) * 1958579545964160604489) * (3917159091928321208978 : Int) = (-66150590864160604489 : Int) * 1958579545964160604489 * 2 := rfl
  have hBridge16 : (q11EdgeS002G027082E2AtanReduced - ((q11EdgeS002G027082E2AtanIndex : Rat) / (4 : Rat))) = N3.frac (-66150590864160604489) (3917159091928321208978) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (1958579545964160604489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1958579545964160604489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (946214477550000000000 : Int) * (1 : Int) * (1958579545964160604489 : Int) = (473107238775000000000 : Int) * 1958579545964160604489 * 2 := rfl
  have hBridge22 : (q11EdgeS002G027082E2AtanReduced * ((q11EdgeS002G027082E2AtanIndex : Rat) / (4 : Rat))) = N3.frac (473107238775000000000) (1958579545964160604489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1958579545964160604489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1958579545964160604489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1958579545964160604489 + (473107238775000000000 : Int) * 1) * (1958579545964160604489 : Int) = (2431686784739160604489 : Int) * 1 * 1958579545964160604489 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G027082E2AtanReduced * ((q11EdgeS002G027082E2AtanIndex : Rat) / (4 : Rat)))) = N3.frac (2431686784739160604489) (1958579545964160604489) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (3917159091928321208978 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1958579545964160604489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4863373569478321208978 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2431686784739160604489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-66150590864160604489 : Int) * 1958579545964160604489 * (4863373569478321208978 : Int) = (-66150590864160604489 : Int) * 3917159091928321208978 * (2431686784739160604489 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G027082E2AtanReduced - ((q11EdgeS002G027082E2AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G027082E2AtanReduced * ((q11EdgeS002G027082E2AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-66150590864160604489) (4863373569478321208978) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G027082E2AtanRatio = N3.frac (-66150590864160604489) (4863373569478321208978) := rfl
  have hInt35 : (4863373569478321208978 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (4863373569478321208978 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-66150590864160604489 : Int) * 4863373569478321208978 = (-66150590864160604489 : Int) * 4863373569478321208978 := rfl
  have hBridge38 : ((q11EdgeS002G027082E2AtanReduced - ((q11EdgeS002G027082E2AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G027082E2AtanReduced * ((q11EdgeS002G027082E2AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G027082E2AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G027082E2AtanDown_exact : rdn q11EdgeS002G027082E2AtanRatio = q11EdgeS002G027082E2AtanDown := by
  have hBridge1 : q11EdgeS002G027082E2AtanRatio = N3.frac (-66150590864160604489) (4863373569478321208978) := rfl
  have hInt2 : 0 < (4863373569478321208978 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-14955327367 : Int) * 4863373569478321208978 ≤ (-66150590864160604489 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 166192348252686814462 rfl
  have hInt4 : (-66150590864160604489 : Int) * 1099511627776 < ((-14955327367 : Int)+1) * 4863373569478321208978 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4697181221225634394515 rfl
  have hBridge5 : (rdn q11EdgeS002G027082E2AtanRatio) = N3.frac (-14955327367) 1099511627776 := root129_rdn_cert (-14955327367 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G027082E2AtanDown = N3.frac (-14955327367) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-14955327367 : Int) * 1099511627776 = (-14955327367 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G027082E2AtanRatio) = q11EdgeS002G027082E2AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G027082E2AtanUp_exact : rup q11EdgeS002G027082E2AtanRatio = q11EdgeS002G027082E2AtanUp := by
  have hBridge1 : q11EdgeS002G027082E2AtanRatio = N3.frac (-66150590864160604489) (4863373569478321208978) := rfl
  have hInt2 : 0 < (4863373569478321208978 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-14955327366 : Int)-1) * 4863373569478321208978 < (-66150590864160604489 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 166192348252686814461 rfl
  have hInt4 : (-66150590864160604489 : Int) * 1099511627776 ≤ (-14955327366 : Int) * 4863373569478321208978 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4697181221225634394516 rfl
  have hBridge5 : (rup q11EdgeS002G027082E2AtanRatio) = N3.frac (-14955327366) 1099511627776 := root129_rup_cert (-14955327366 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G027082E2AtanUp = N3.frac (-7477663683) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-14955327366 : Int) * 549755813888 = (-7477663683 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G027082E2AtanRatio) = q11EdgeS002G027082E2AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G027082E2AtanH0 : Rat := ((8946944100568798495837077648655404903169686218203498435698463215171598213151155683975268751754836464484550509516725348543093 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS002G027082E2AtanH1 : Rat := ((2466791205550001488064138437498319866777825890700511306834135920787888849625574814545961286254816123 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS002G027082E2AtanH2 : Rat := ((1224263232526103555015003378854084692631439605310490501950746054328246737813 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS002G027082E2AtanH3 : Rat := ((144667845175343544469902584254881035547380746730719 : Rat) / (693 * 2 ^ 160))
def q11EdgeS002G027082E2AtanH4 : Rat := ((13296171059411033669393735 : Rat) / (99 * 2 ^ 80))
def q11EdgeS002G027082E2AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G027082E2AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G027082E2AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G027082E2AtanP1 : Rat := ((223661816654139152689 : Rat) / (1 * 2 ^ 80))
def q11EdgeS002G027082E2AtanP2 : Rat := ((50024608229029758042144077528682855930721 : Rat) / (1 * 2 ^ 160))
def q11EdgeS002G027082E2AtanP3 : Rat := ((11188594753916394442283251691964810073003557522058493424858769 : Rat) / (1 * 2 ^ 240))
def q11EdgeS002G027082E2AtanP4 : Rat := ((2502461428467911785240839984630997005340654740603422048389987134097496843151579841 : Rat) / (1 * 2 ^ 320))
def q11EdgeS002G027082E2AtanP5 : Rat := ((559705069198045246069672666950621283450204701311202610980157981936568605523697516202078025583473342449 : Rat) / (1 * 2 ^ 400))
def q11EdgeS002G027082E2AtanP6 : Rat := ((125184652567365463107057281214839324403385828825247758955078077456993161215364972469835972534455276315972544455207596195361 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS002G027082E2AtanH6_exact : hsum (-q11EdgeS002G027082E2AtanDown ^ 2) 6 0 = q11EdgeS002G027082E2AtanH6 := by
  have hBridge1 : q11EdgeS002G027082E2AtanDown = N3.frac (-14955327367) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-14955327367 : Int) * (-14955327367 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (223661816654139152689 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G027082E2AtanDown * q11EdgeS002G027082E2AtanDown) = N3.frac (223661816654139152689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G027082E2AtanDown ^ 2) = (q11EdgeS002G027082E2AtanDown * q11EdgeS002G027082E2AtanDown) := pow_two q11EdgeS002G027082E2AtanDown
  have hBridge8 : (q11EdgeS002G027082E2AtanDown ^ 2) = N3.frac (223661816654139152689) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G027082E2AtanDown ^ 2)) = N3.frac (-223661816654139152689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (223661816654139152689) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G027082E2AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G027082E2AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G027082E2AtanH5_exact : hsum (-q11EdgeS002G027082E2AtanDown ^ 2) 5 1 = q11EdgeS002G027082E2AtanH5 := by
  have hBridge1 : q11EdgeS002G027082E2AtanDown = N3.frac (-14955327367) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-14955327367 : Int) * (-14955327367 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (223661816654139152689 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G027082E2AtanDown * q11EdgeS002G027082E2AtanDown) = N3.frac (223661816654139152689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G027082E2AtanDown ^ 2) = (q11EdgeS002G027082E2AtanDown * q11EdgeS002G027082E2AtanDown) := pow_two q11EdgeS002G027082E2AtanDown
  have hBridge8 : (q11EdgeS002G027082E2AtanDown ^ 2) = N3.frac (223661816654139152689) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G027082E2AtanDown ^ 2)) = N3.frac (-223661816654139152689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (223661816654139152689) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G027082E2AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G027082E2AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-223661816654139152689 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G027082E2AtanDown ^ 2)) * q11EdgeS002G027082E2AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G027082E2AtanDown ^ 2)) * q11EdgeS002G027082E2AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G027082E2AtanDown ^ 2)) * q11EdgeS002G027082E2AtanH6)) = q11EdgeS002G027082E2AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G027082E2AtanDown ^ 2) 5 0 q11EdgeS002G027082E2AtanH6 q11EdgeS002G027082E2AtanH5 q11EdgeS002G027082E2AtanH6_exact hBridge33
private theorem root158SharedFracBridge_0f10bbdaeafaf895 : q11EdgeS002G027082E2AtanH4 = N3.frac (13296171059411033669393735) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS002G027082E2AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G027082E2AtanH4_exact : hsum (-q11EdgeS002G027082E2AtanDown ^ 2) 4 2 = q11EdgeS002G027082E2AtanH4 := by
  have hBridge1 : q11EdgeS002G027082E2AtanDown = N3.frac (-14955327367) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-14955327367 : Int) * (-14955327367 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (223661816654139152689 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G027082E2AtanDown * q11EdgeS002G027082E2AtanDown) = N3.frac (223661816654139152689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G027082E2AtanDown ^ 2) = (q11EdgeS002G027082E2AtanDown * q11EdgeS002G027082E2AtanDown) := pow_two q11EdgeS002G027082E2AtanDown
  have hBridge8 : (q11EdgeS002G027082E2AtanDown ^ 2) = N3.frac (223661816654139152689) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G027082E2AtanDown ^ 2)) = N3.frac (-223661816654139152689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (223661816654139152689) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G027082E2AtanH4 = N3.frac (13296171059411033669393735) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_0f10bbdaeafaf895
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G027082E2AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-223661816654139152689 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-223661816654139152689 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G027082E2AtanDown ^ 2)) * q11EdgeS002G027082E2AtanH5) = N3.frac (-223661816654139152689) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-223661816654139152689 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13296171059411033669393735 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G027082E2AtanDown ^ 2)) * q11EdgeS002G027082E2AtanH5)) = N3.frac (13296171059411033669393735) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13296171059411033669393735 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13296171059411033669393735 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G027082E2AtanDown ^ 2)) * q11EdgeS002G027082E2AtanH5)) = q11EdgeS002G027082E2AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G027082E2AtanDown ^ 2) 4 1 q11EdgeS002G027082E2AtanH5 q11EdgeS002G027082E2AtanH4 q11EdgeS002G027082E2AtanH5_exact hBridge33
private theorem root158SharedFracBridge_81dbf9762d7b7a06 : q11EdgeS002G027082E2AtanH3 = N3.frac (144667845175343544469902584254881035547380746730719) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS002G027082E2AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G027082E2AtanH3_exact : hsum (-q11EdgeS002G027082E2AtanDown ^ 2) 3 3 = q11EdgeS002G027082E2AtanH3 := by
  have hBridge1 : q11EdgeS002G027082E2AtanDown = N3.frac (-14955327367) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-14955327367 : Int) * (-14955327367 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (223661816654139152689 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G027082E2AtanDown * q11EdgeS002G027082E2AtanDown) = N3.frac (223661816654139152689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G027082E2AtanDown ^ 2) = (q11EdgeS002G027082E2AtanDown * q11EdgeS002G027082E2AtanDown) := pow_two q11EdgeS002G027082E2AtanDown
  have hBridge8 : (q11EdgeS002G027082E2AtanDown ^ 2) = N3.frac (223661816654139152689) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G027082E2AtanDown ^ 2)) = N3.frac (-223661816654139152689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (223661816654139152689) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G027082E2AtanH3 = N3.frac (144667845175343544469902584254881035547380746730719) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_81dbf9762d7b7a06
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G027082E2AtanH4 = N3.frac (13296171059411033669393735) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_0f10bbdaeafaf895
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-223661816654139152689 : Int) * (13296171059411033669393735 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-2973845773692061751744883432997628365225003415 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G027082E2AtanDown ^ 2)) * q11EdgeS002G027082E2AtanH4) = N3.frac (-2973845773692061751744883432997628365225003415) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-2973845773692061751744883432997628365225003415 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144667845175343544469902584254881035547380746730719 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G027082E2AtanDown ^ 2)) * q11EdgeS002G027082E2AtanH4)) = N3.frac (144667845175343544469902584254881035547380746730719) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144667845175343544469902584254881035547380746730719 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144667845175343544469902584254881035547380746730719 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G027082E2AtanDown ^ 2)) * q11EdgeS002G027082E2AtanH4)) = q11EdgeS002G027082E2AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G027082E2AtanDown ^ 2) 3 2 q11EdgeS002G027082E2AtanH4 q11EdgeS002G027082E2AtanH3 q11EdgeS002G027082E2AtanH4_exact hBridge33
private theorem root158SharedFracBridge_26f399bd290c86f6 : q11EdgeS002G027082E2AtanH2 = N3.frac (1224263232526103555015003378854084692631439605310490501950746054328246737813) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS002G027082E2AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G027082E2AtanH2_exact : hsum (-q11EdgeS002G027082E2AtanDown ^ 2) 2 4 = q11EdgeS002G027082E2AtanH2 := by
  have hBridge1 : q11EdgeS002G027082E2AtanDown = N3.frac (-14955327367) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-14955327367 : Int) * (-14955327367 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (223661816654139152689 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G027082E2AtanDown * q11EdgeS002G027082E2AtanDown) = N3.frac (223661816654139152689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G027082E2AtanDown ^ 2) = (q11EdgeS002G027082E2AtanDown * q11EdgeS002G027082E2AtanDown) := pow_two q11EdgeS002G027082E2AtanDown
  have hBridge8 : (q11EdgeS002G027082E2AtanDown ^ 2) = N3.frac (223661816654139152689) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G027082E2AtanDown ^ 2)) = N3.frac (-223661816654139152689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (223661816654139152689) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G027082E2AtanH2 = N3.frac (1224263232526103555015003378854084692631439605310490501950746054328246737813) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_26f399bd290c86f6
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G027082E2AtanH3 = N3.frac (144667845175343544469902584254881035547380746730719) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_81dbf9762d7b7a06
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-223661816654139152689 : Int) * (144667845175343544469902584254881035547380746730719 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-32356673063357077244357832151567767401347044862687205505408633507753391 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G027082E2AtanDown ^ 2)) * q11EdgeS002G027082E2AtanH3) = N3.frac (-32356673063357077244357832151567767401347044862687205505408633507753391) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-32356673063357077244357832151567767401347044862687205505408633507753391 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1224263232526103555015003378854084692631439605310490501950746054328246737813 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G027082E2AtanDown ^ 2)) * q11EdgeS002G027082E2AtanH3)) = N3.frac (1224263232526103555015003378854084692631439605310490501950746054328246737813) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1224263232526103555015003378854084692631439605310490501950746054328246737813 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1224263232526103555015003378854084692631439605310490501950746054328246737813 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G027082E2AtanDown ^ 2)) * q11EdgeS002G027082E2AtanH3)) = q11EdgeS002G027082E2AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G027082E2AtanDown ^ 2) 2 3 q11EdgeS002G027082E2AtanH3 q11EdgeS002G027082E2AtanH2 q11EdgeS002G027082E2AtanH3_exact hBridge33
private theorem root158SharedFracBridge_cece687b25b9ff82 : q11EdgeS002G027082E2AtanH1 = N3.frac (2466791205550001488064138437498319866777825890700511306834135920787888849625574814545961286254816123) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS002G027082E2AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G027082E2AtanH1_exact : hsum (-q11EdgeS002G027082E2AtanDown ^ 2) 1 5 = q11EdgeS002G027082E2AtanH1 := by
  have hBridge1 : q11EdgeS002G027082E2AtanDown = N3.frac (-14955327367) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-14955327367 : Int) * (-14955327367 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (223661816654139152689 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G027082E2AtanDown * q11EdgeS002G027082E2AtanDown) = N3.frac (223661816654139152689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G027082E2AtanDown ^ 2) = (q11EdgeS002G027082E2AtanDown * q11EdgeS002G027082E2AtanDown) := pow_two q11EdgeS002G027082E2AtanDown
  have hBridge8 : (q11EdgeS002G027082E2AtanDown ^ 2) = N3.frac (223661816654139152689) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G027082E2AtanDown ^ 2)) = N3.frac (-223661816654139152689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (223661816654139152689) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G027082E2AtanH1 = N3.frac (2466791205550001488064138437498319866777825890700511306834135920787888849625574814545961286254816123) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_cece687b25b9ff82
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G027082E2AtanH2 = N3.frac (1224263232526103555015003378854084692631439605310490501950746054328246737813) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_26f399bd290c86f6
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-223661816654139152689 : Int) * (1224263232526103555015003378854084692631439605310490501950746054328246737813 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-273820938649657102111633127512825588297832621422642454697136246774933651065020730559924156929157 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G027082E2AtanDown ^ 2)) * q11EdgeS002G027082E2AtanH2) = N3.frac (-273820938649657102111633127512825588297832621422642454697136246774933651065020730559924156929157) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-273820938649657102111633127512825588297832621422642454697136246774933651065020730559924156929157 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2466791205550001488064138437498319866777825890700511306834135920787888849625574814545961286254816123 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G027082E2AtanDown ^ 2)) * q11EdgeS002G027082E2AtanH2)) = N3.frac (2466791205550001488064138437498319866777825890700511306834135920787888849625574814545961286254816123) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2466791205550001488064138437498319866777825890700511306834135920787888849625574814545961286254816123 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2466791205550001488064138437498319866777825890700511306834135920787888849625574814545961286254816123 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G027082E2AtanDown ^ 2)) * q11EdgeS002G027082E2AtanH2)) = q11EdgeS002G027082E2AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G027082E2AtanDown ^ 2) 1 4 q11EdgeS002G027082E2AtanH2 q11EdgeS002G027082E2AtanH1 q11EdgeS002G027082E2AtanH2_exact hBridge33
private theorem root158SharedFracBridge_7ebba44c628a1faa : q11EdgeS002G027082E2AtanH0 = N3.frac (8946944100568798495837077648655404903169686218203498435698463215171598213151155683975268751754836464484550509516725348543093) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS002G027082E2AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G027082E2AtanH0_exact : hsum (-q11EdgeS002G027082E2AtanDown ^ 2) 0 6 = q11EdgeS002G027082E2AtanH0 := by
  have hBridge1 : q11EdgeS002G027082E2AtanDown = N3.frac (-14955327367) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-14955327367 : Int) * (-14955327367 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (223661816654139152689 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G027082E2AtanDown * q11EdgeS002G027082E2AtanDown) = N3.frac (223661816654139152689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G027082E2AtanDown ^ 2) = (q11EdgeS002G027082E2AtanDown * q11EdgeS002G027082E2AtanDown) := pow_two q11EdgeS002G027082E2AtanDown
  have hBridge8 : (q11EdgeS002G027082E2AtanDown ^ 2) = N3.frac (223661816654139152689) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G027082E2AtanDown ^ 2)) = N3.frac (-223661816654139152689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (223661816654139152689) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G027082E2AtanH0 = N3.frac (8946944100568798495837077648655404903169686218203498435698463215171598213151155683975268751754836464484550509516725348543093) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_7ebba44c628a1faa
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G027082E2AtanH1 = N3.frac (2466791205550001488064138437498319866777825890700511306834135920787888849625574814545961286254816123) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_cece687b25b9ff82
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-223661816654139152689 : Int) * (2466791205550001488064138437498319866777825890700511306834135920787888849625574814545961286254816123 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-551727002339767320682282335031241382744353949761036259771455241745797137199055416452397360841121440853981368844716004747 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G027082E2AtanDown ^ 2)) * q11EdgeS002G027082E2AtanH1) = N3.frac (-551727002339767320682282335031241382744353949761036259771455241745797137199055416452397360841121440853981368844716004747) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-551727002339767320682282335031241382744353949761036259771455241745797137199055416452397360841121440853981368844716004747 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8946944100568798495837077648655404903169686218203498435698463215171598213151155683975268751754836464484550509516725348543093 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G027082E2AtanDown ^ 2)) * q11EdgeS002G027082E2AtanH1)) = N3.frac (8946944100568798495837077648655404903169686218203498435698463215171598213151155683975268751754836464484550509516725348543093) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8946944100568798495837077648655404903169686218203498435698463215171598213151155683975268751754836464484550509516725348543093 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8946944100568798495837077648655404903169686218203498435698463215171598213151155683975268751754836464484550509516725348543093 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G027082E2AtanDown ^ 2)) * q11EdgeS002G027082E2AtanH1)) = q11EdgeS002G027082E2AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G027082E2AtanDown ^ 2) 0 5 q11EdgeS002G027082E2AtanH1 q11EdgeS002G027082E2AtanH0 q11EdgeS002G027082E2AtanH1_exact hBridge33
theorem q11EdgeS002G027082E2AtanP0_exact : (q11EdgeS002G027082E2AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G027082E2AtanP0 := by
  have hBridge1 : q11EdgeS002G027082E2AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G027082E2AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_a10cf7c1ab11afbb : q11EdgeS002G027082E2AtanP1 = N3.frac (223661816654139152689) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS002G027082E2AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G027082E2AtanP1_exact : (q11EdgeS002G027082E2AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G027082E2AtanP1 := by
  have hBridge1 : q11EdgeS002G027082E2AtanP1 = N3.frac (223661816654139152689) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_a10cf7c1ab11afbb
  have hBridge2 : q11EdgeS002G027082E2AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G027082E2AtanDown = N3.frac (-14955327367) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-14955327367 : Int) * (-14955327367 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (223661816654139152689 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G027082E2AtanDown * q11EdgeS002G027082E2AtanDown) = N3.frac (223661816654139152689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G027082E2AtanDown ^ 2) = (q11EdgeS002G027082E2AtanDown * q11EdgeS002G027082E2AtanDown) := pow_two q11EdgeS002G027082E2AtanDown
  have hBridge10 : (q11EdgeS002G027082E2AtanDown ^ 2) = N3.frac (223661816654139152689) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (223661816654139152689 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (223661816654139152689 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G027082E2AtanP0 * (q11EdgeS002G027082E2AtanDown ^ 2)) = N3.frac (223661816654139152689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (223661816654139152689 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (223661816654139152689 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G027082E2AtanP0 * (q11EdgeS002G027082E2AtanDown ^ 2)) = q11EdgeS002G027082E2AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G027082E2AtanDown ^ 2) 0 q11EdgeS002G027082E2AtanP0 q11EdgeS002G027082E2AtanP1 q11EdgeS002G027082E2AtanP0_exact hBridge19
private theorem root158SharedFracBridge_8c64005f5e229b91 : q11EdgeS002G027082E2AtanP2 = N3.frac (50024608229029758042144077528682855930721) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS002G027082E2AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G027082E2AtanP2_exact : (q11EdgeS002G027082E2AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G027082E2AtanP2 := by
  have hBridge1 : q11EdgeS002G027082E2AtanP2 = N3.frac (50024608229029758042144077528682855930721) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_8c64005f5e229b91
  have hBridge2 : q11EdgeS002G027082E2AtanP1 = N3.frac (223661816654139152689) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_a10cf7c1ab11afbb
  have hBridge3 : q11EdgeS002G027082E2AtanDown = N3.frac (-14955327367) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-14955327367 : Int) * (-14955327367 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (223661816654139152689 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G027082E2AtanDown * q11EdgeS002G027082E2AtanDown) = N3.frac (223661816654139152689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G027082E2AtanDown ^ 2) = (q11EdgeS002G027082E2AtanDown * q11EdgeS002G027082E2AtanDown) := pow_two q11EdgeS002G027082E2AtanDown
  have hBridge10 : (q11EdgeS002G027082E2AtanDown ^ 2) = N3.frac (223661816654139152689) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (223661816654139152689 : Int) * (223661816654139152689 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (50024608229029758042144077528682855930721 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G027082E2AtanP1 * (q11EdgeS002G027082E2AtanDown ^ 2)) = N3.frac (50024608229029758042144077528682855930721) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (50024608229029758042144077528682855930721 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (50024608229029758042144077528682855930721 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G027082E2AtanP1 * (q11EdgeS002G027082E2AtanDown ^ 2)) = q11EdgeS002G027082E2AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G027082E2AtanDown ^ 2) 1 q11EdgeS002G027082E2AtanP1 q11EdgeS002G027082E2AtanP2 q11EdgeS002G027082E2AtanP1_exact hBridge19
private theorem root158SharedFracBridge_5748ea6aab4c6c7a : q11EdgeS002G027082E2AtanP3 = N3.frac (11188594753916394442283251691964810073003557522058493424858769) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS002G027082E2AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G027082E2AtanP3_exact : (q11EdgeS002G027082E2AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G027082E2AtanP3 := by
  have hBridge1 : q11EdgeS002G027082E2AtanP3 = N3.frac (11188594753916394442283251691964810073003557522058493424858769) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_5748ea6aab4c6c7a
  have hBridge2 : q11EdgeS002G027082E2AtanP2 = N3.frac (50024608229029758042144077528682855930721) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_8c64005f5e229b91
  have hBridge3 : q11EdgeS002G027082E2AtanDown = N3.frac (-14955327367) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-14955327367 : Int) * (-14955327367 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (223661816654139152689 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G027082E2AtanDown * q11EdgeS002G027082E2AtanDown) = N3.frac (223661816654139152689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G027082E2AtanDown ^ 2) = (q11EdgeS002G027082E2AtanDown * q11EdgeS002G027082E2AtanDown) := pow_two q11EdgeS002G027082E2AtanDown
  have hBridge10 : (q11EdgeS002G027082E2AtanDown ^ 2) = N3.frac (223661816654139152689) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (50024608229029758042144077528682855930721 : Int) * (223661816654139152689 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (11188594753916394442283251691964810073003557522058493424858769 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G027082E2AtanP2 * (q11EdgeS002G027082E2AtanDown ^ 2)) = N3.frac (11188594753916394442283251691964810073003557522058493424858769) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (11188594753916394442283251691964810073003557522058493424858769 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (11188594753916394442283251691964810073003557522058493424858769 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G027082E2AtanP2 * (q11EdgeS002G027082E2AtanDown ^ 2)) = q11EdgeS002G027082E2AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G027082E2AtanDown ^ 2) 2 q11EdgeS002G027082E2AtanP2 q11EdgeS002G027082E2AtanP3 q11EdgeS002G027082E2AtanP2_exact hBridge19
private theorem root158SharedFracBridge_01881643f09c4b41 : q11EdgeS002G027082E2AtanP4 = N3.frac (2502461428467911785240839984630997005340654740603422048389987134097496843151579841) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS002G027082E2AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G027082E2AtanP4_exact : (q11EdgeS002G027082E2AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G027082E2AtanP4 := by
  have hBridge1 : q11EdgeS002G027082E2AtanP4 = N3.frac (2502461428467911785240839984630997005340654740603422048389987134097496843151579841) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_01881643f09c4b41
  have hBridge2 : q11EdgeS002G027082E2AtanP3 = N3.frac (11188594753916394442283251691964810073003557522058493424858769) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_5748ea6aab4c6c7a
  have hBridge3 : q11EdgeS002G027082E2AtanDown = N3.frac (-14955327367) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-14955327367 : Int) * (-14955327367 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (223661816654139152689 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G027082E2AtanDown * q11EdgeS002G027082E2AtanDown) = N3.frac (223661816654139152689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G027082E2AtanDown ^ 2) = (q11EdgeS002G027082E2AtanDown * q11EdgeS002G027082E2AtanDown) := pow_two q11EdgeS002G027082E2AtanDown
  have hBridge10 : (q11EdgeS002G027082E2AtanDown ^ 2) = N3.frac (223661816654139152689) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (11188594753916394442283251691964810073003557522058493424858769 : Int) * (223661816654139152689 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (2502461428467911785240839984630997005340654740603422048389987134097496843151579841 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G027082E2AtanP3 * (q11EdgeS002G027082E2AtanDown ^ 2)) = N3.frac (2502461428467911785240839984630997005340654740603422048389987134097496843151579841) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2502461428467911785240839984630997005340654740603422048389987134097496843151579841 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (2502461428467911785240839984630997005340654740603422048389987134097496843151579841 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G027082E2AtanP3 * (q11EdgeS002G027082E2AtanDown ^ 2)) = q11EdgeS002G027082E2AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G027082E2AtanDown ^ 2) 3 q11EdgeS002G027082E2AtanP3 q11EdgeS002G027082E2AtanP4 q11EdgeS002G027082E2AtanP3_exact hBridge19
private theorem root158SharedFracBridge_e29e09bfc79a544f : q11EdgeS002G027082E2AtanP5 = N3.frac (559705069198045246069672666950621283450204701311202610980157981936568605523697516202078025583473342449) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS002G027082E2AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G027082E2AtanP5_exact : (q11EdgeS002G027082E2AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G027082E2AtanP5 := by
  have hBridge1 : q11EdgeS002G027082E2AtanP5 = N3.frac (559705069198045246069672666950621283450204701311202610980157981936568605523697516202078025583473342449) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_e29e09bfc79a544f
  have hBridge2 : q11EdgeS002G027082E2AtanP4 = N3.frac (2502461428467911785240839984630997005340654740603422048389987134097496843151579841) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_01881643f09c4b41
  have hBridge3 : q11EdgeS002G027082E2AtanDown = N3.frac (-14955327367) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-14955327367 : Int) * (-14955327367 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (223661816654139152689 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G027082E2AtanDown * q11EdgeS002G027082E2AtanDown) = N3.frac (223661816654139152689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G027082E2AtanDown ^ 2) = (q11EdgeS002G027082E2AtanDown * q11EdgeS002G027082E2AtanDown) := pow_two q11EdgeS002G027082E2AtanDown
  have hBridge10 : (q11EdgeS002G027082E2AtanDown ^ 2) = N3.frac (223661816654139152689) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2502461428467911785240839984630997005340654740603422048389987134097496843151579841 : Int) * (223661816654139152689 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (559705069198045246069672666950621283450204701311202610980157981936568605523697516202078025583473342449 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G027082E2AtanP4 * (q11EdgeS002G027082E2AtanDown ^ 2)) = N3.frac (559705069198045246069672666950621283450204701311202610980157981936568605523697516202078025583473342449) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (559705069198045246069672666950621283450204701311202610980157981936568605523697516202078025583473342449 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (559705069198045246069672666950621283450204701311202610980157981936568605523697516202078025583473342449 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G027082E2AtanP4 * (q11EdgeS002G027082E2AtanDown ^ 2)) = q11EdgeS002G027082E2AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G027082E2AtanDown ^ 2) 4 q11EdgeS002G027082E2AtanP4 q11EdgeS002G027082E2AtanP5 q11EdgeS002G027082E2AtanP4_exact hBridge19
private theorem root158SharedFracBridge_5dcbf079972a5fc8 : q11EdgeS002G027082E2AtanP6 = N3.frac (125184652567365463107057281214839324403385828825247758955078077456993161215364972469835972534455276315972544455207596195361) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS002G027082E2AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G027082E2AtanP6_exact : (q11EdgeS002G027082E2AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G027082E2AtanP6 := by
  have hBridge1 : q11EdgeS002G027082E2AtanP6 = N3.frac (125184652567365463107057281214839324403385828825247758955078077456993161215364972469835972534455276315972544455207596195361) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_5dcbf079972a5fc8
  have hBridge2 : q11EdgeS002G027082E2AtanP5 = N3.frac (559705069198045246069672666950621283450204701311202610980157981936568605523697516202078025583473342449) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_e29e09bfc79a544f
  have hBridge3 : q11EdgeS002G027082E2AtanDown = N3.frac (-14955327367) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-14955327367 : Int) * (-14955327367 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (223661816654139152689 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G027082E2AtanDown * q11EdgeS002G027082E2AtanDown) = N3.frac (223661816654139152689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G027082E2AtanDown ^ 2) = (q11EdgeS002G027082E2AtanDown * q11EdgeS002G027082E2AtanDown) := pow_two q11EdgeS002G027082E2AtanDown
  have hBridge10 : (q11EdgeS002G027082E2AtanDown ^ 2) = N3.frac (223661816654139152689) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (559705069198045246069672666950621283450204701311202610980157981936568605523697516202078025583473342449 : Int) * (223661816654139152689 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (125184652567365463107057281214839324403385828825247758955078077456993161215364972469835972534455276315972544455207596195361 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G027082E2AtanP5 * (q11EdgeS002G027082E2AtanDown ^ 2)) = N3.frac (125184652567365463107057281214839324403385828825247758955078077456993161215364972469835972534455276315972544455207596195361) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (125184652567365463107057281214839324403385828825247758955078077456993161215364972469835972534455276315972544455207596195361 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (125184652567365463107057281214839324403385828825247758955078077456993161215364972469835972534455276315972544455207596195361 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G027082E2AtanP5 * (q11EdgeS002G027082E2AtanDown ^ 2)) = q11EdgeS002G027082E2AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G027082E2AtanDown ^ 2) 5 q11EdgeS002G027082E2AtanP5 q11EdgeS002G027082E2AtanP6 q11EdgeS002G027082E2AtanP5_exact hBridge19
def q11EdgeS002G027082E2AtanSeries : QI := ⟨((-2102875946389294949008825876517854761079749568369664267383080084706487903447672356748760296153899313785741184843439518103665954350955273420824477992435506353183 : Rat) / (45045 * 2 ^ 520)), ((-2102875946248675785559829032265469662948592427601141142958961988029096477078825996625050732588545195357323246619795937987846015151475970035786443082442376080353 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS002G027082E2AtanShifted : QI := ⟨((6635932549758386090299141723852990599160449667586776079919623502447259754831309363378436406063350840716764666484338610842327993303244518073983323287781998391176544274935069713 : Rat) / (4295825958251953125 * 2 ^ 520)), ((1327186509954359315754294158398845891198911928327761591929207998089718770394742653532453332694173231857615862979226295897604852188724959733002290475517458264033547581644626531 : Rat) / (859165191650390625 * 2 ^ 520))⟩
def q11EdgeS002G027082E2AtanPositive : QI := ⟨((3305088085737740070240299567174233800186974634458623719648348467244804660442197676989267856845804238439719502220344322984440990903221459348418463920205530564663436364784575901 : Rat) / (859165191650390625 * 2 ^ 520)), ((16525440428702110839747551843978748713036355211291950079873958144707362326074529719068114715066060793432270610167924659947332067499750549032425544351387649517351967219842663407 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS002G027082E2AtanValue : QI := ⟨((1232277294071 : Rat) / 1099511627776), ((1232277294073 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_28bb72f9bd46eb69 : q11EdgeS002G027082E2AtanSeries.lo = N3.frac (-2102875946389294949008825876517854761079749568369664267383080084706487903447672356748760296153899313785741184843439518103665954350955273420824477992435506353183) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G027082E2AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_bed14c4a189829d4 : q11EdgeS002G027082E2AtanSeries.hi = N3.frac (-2102875946248675785559829032265469662948592427601141142958961988029096477078825996625050732588545195357323246619795937987846015151475970035786443082442376080353) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G027082E2AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G027082E2AtanSeries_exact : atser q11EdgeS002G027082E2AtanRatio = q11EdgeS002G027082E2AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G027082E2AtanRatio q11EdgeS002G027082E2AtanDown q11EdgeS002G027082E2AtanUp q11EdgeS002G027082E2AtanH0 q11EdgeS002G027082E2AtanP6 q11EdgeS002G027082E2AtanSeries
    q11EdgeS002G027082E2AtanDown_exact q11EdgeS002G027082E2AtanUp_exact q11EdgeS002G027082E2AtanH0_exact q11EdgeS002G027082E2AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G027082E2AtanDown = N3.frac (-14955327367) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G027082E2AtanUp = N3.frac (-7477663683) (549755813888) := rfl
  have hBridge6 : q11EdgeS002G027082E2AtanH0 = N3.frac (8946944100568798495837077648655404903169686218203498435698463215171598213151155683975268751754836464484550509516725348543093) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_7ebba44c628a1faa
  have hBridge7 : q11EdgeS002G027082E2AtanP6 = N3.frac (125184652567365463107057281214839324403385828825247758955078077456993161215364972469835972534455276315972544455207596195361) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_5dcbf079972a5fc8
  have hInt8 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-14955327367 : Int) * 1 < (0 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 14955327366 rfl
  have hBridge11 : q11EdgeS002G027082E2AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (-14955327367 : Int) * (8946944100568798495837077648655404903169686218203498435698463215171598213151155683975268751754836464484550509516725348543093 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (-133804477958255752411100682932240187700839593343901513730542916681698612358267777908232940114299035051915321783669276549289132321726131 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G027082E2AtanDown * q11EdgeS002G027082E2AtanH0) = N3.frac (-133804477958255752411100682932240187700839593343901513730542916681698612358267777908232940114299035051915321783669276549289132321726131) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS002G027082E2AtanDown) = N3.frac (14955327367) (1099511627776) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-14955327367) (1099511627776))
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (14955327367 : Int) * (125184652567365463107057281214839324403385828825247758955078077456993161215364972469835972534455276315972544455207596195361 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (1872177460469107521495602608588901554757747033290205270056298495414315589455990753671339502045599344325811133311590269046767441744487 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS002G027082E2AtanDown) * q11EdgeS002G027082E2AtanP6) = N3.frac (1872177460469107521495602608588901554757747033290205270056298495414315589455990753671339502045599344325811133311590269046767441744487) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1872177460469107521495602608588901554757747033290205270056298495414315589455990753671339502045599344325811133311590269046767441744487 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (1872177460469107521495602608588901554757747033290205270056298495414315589455990753671339502045599344325811133311590269046767441744487 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS002G027082E2AtanDown) * q11EdgeS002G027082E2AtanP6) / (13 : Rat)) = N3.frac (1872177460469107521495602608588901554757747033290205270056298495414315589455990753671339502045599344325811133311590269046767441744487) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt33 : ((-133804477958255752411100682932240187700839593343901513730542916681698612358267777908232940114299035051915321783669276549289132321726131 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (1872177460469107521495602608588901554757747033290205270056298495414315589455990753671339502045599344325811133311590269046767441744487 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (-2102875946389294949008825876517854761079749568369664267383080084706487903447672356748760296153899313785741184843439518103665954350955273420824477992435506353183 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS002G027082E2AtanDown * q11EdgeS002G027082E2AtanH0) - (((-q11EdgeS002G027082E2AtanDown) * q11EdgeS002G027082E2AtanP6) / (13 : Rat))) = N3.frac (-2102875946389294949008825876517854761079749568369664267383080084706487903447672356748760296153899313785741184843439518103665954350955273420824477992435506353183) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt36 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt38 : ((-133804477958255752411100682932240187700839593343901513730542916681698612358267777908232940114299035051915321783669276549289132321726131 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (1872177460469107521495602608588901554757747033290205270056298495414315589455990753671339502045599344325811133311590269046767441744487 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (-2102875946389294949008812902328053710164625603843586746295305613519547202325150866600187074946864383769818242460690342100209776479801424100259983894064217058273 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS002G027082E2AtanDown * q11EdgeS002G027082E2AtanH0) + (((-q11EdgeS002G027082E2AtanDown) * q11EdgeS002G027082E2AtanP6) / (13 : Rat))) = N3.frac (-2102875946389294949008812902328053710164625603843586746295305613519547202325150866600187074946864383769818242460690342100209776479801424100259983894064217058273) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-7477663683 : Int) * 1099511627776 - (-14955327367 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge44 : (q11EdgeS002G027082E2AtanUp - q11EdgeS002G027082E2AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt48 : ((-2102875946389294949008812902328053710164625603843586746295305613519547202325150866600187074946864383769818242460690342100209776479801424100259983894064217058273 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (-2102875946248675785559829032265469662948592427601141142958961988029096477078825996625050732588545195357323246619795937987846015151475970035786443082442376080353 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS002G027082E2AtanDown * q11EdgeS002G027082E2AtanH0) + (((-q11EdgeS002G027082E2AtanDown) * q11EdgeS002G027082E2AtanP6) / (13 : Rat))) + (q11EdgeS002G027082E2AtanUp - q11EdgeS002G027082E2AtanDown)) = N3.frac (-2102875946248675785559829032265469662948592427601141142958961988029096477078825996625050732588545195357323246619795937987846015151475970035786443082442376080353) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS002G027082E2AtanSeries.lo = N3.frac (-2102875946389294949008825876517854761079749568369664267383080084706487903447672356748760296153899313785741184843439518103665954350955273420824477992435506353183) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_28bb72f9bd46eb69
  have hBridge53 : q11EdgeS002G027082E2AtanSeries.hi = N3.frac (-2102875946248675785559829032265469662948592427601141142958961988029096477078825996625050732588545195357323246619795937987846015151475970035786443082442376080353) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_bed14c4a189829d4
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt56 : (-2102875946389294949008825876517854761079749568369664267383080084706487903447672356748760296153899313785741184843439518103665954350955273420824477992435506353183 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (-2102875946389294949008825876517854761079749568369664267383080084706487903447672356748760296153899313785741184843439518103665954350955273420824477992435506353183 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS002G027082E2AtanDown * q11EdgeS002G027082E2AtanH0) - (((-q11EdgeS002G027082E2AtanDown) * q11EdgeS002G027082E2AtanP6) / (13 : Rat))) = q11EdgeS002G027082E2AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt60 : (-2102875946248675785559829032265469662948592427601141142958961988029096477078825996625050732588545195357323246619795937987846015151475970035786443082442376080353 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (-2102875946248675785559829032265469662948592427601141142958961988029096477078825996625050732588545195357323246619795937987846015151475970035786443082442376080353 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS002G027082E2AtanDown * q11EdgeS002G027082E2AtanH0) + (((-q11EdgeS002G027082E2AtanDown) * q11EdgeS002G027082E2AtanP6) / (13 : Rat))) + (q11EdgeS002G027082E2AtanUp - q11EdgeS002G027082E2AtanDown)) = q11EdgeS002G027082E2AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_0d27e73a4533141a : q11EdgeS002G027082E2AtanShifted.lo = N3.frac (6635932549758386090299141723852990599160449667586776079919623502447259754831309363378436406063350840716764666484338610842327993303244518073983323287781998391176544274935069713) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G027082E2AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_15d38cf7f464ac4a : q11EdgeS002G027082E2AtanShifted.hi = N3.frac (1327186509954359315754294158398845891198911928327761591929207998089718770394742653532453332694173231857615862979226295897604852188724959733002290475517458264033547581644626531) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G027082E2AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G027082E2AtanShifted_exact : atanS q11EdgeS002G027082E2AtanReduced = q11EdgeS002G027082E2AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G027082E2AtanReduced q11EdgeS002G027082E2AtanRatio q11EdgeS002G027082E2AtanIndex q11EdgeS002G027082E2AtanSeries q11EdgeS002G027082E2AtanShifted
    q11EdgeS002G027082E2AtanIndex_exact q11EdgeS002G027082E2AtanRatio_exact q11EdgeS002G027082E2AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 2).lo = N3.frac (463647609000806116214) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 2).hi = N3.frac (463647609000806116215) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS002G027082E2AtanSeries.lo = N3.frac (-2102875946389294949008825876517854761079749568369664267383080084706487903447672356748760296153899313785741184843439518103665954350955273420824477992435506353183) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_28bb72f9bd46eb69
  have hBridge9 : q11EdgeS002G027082E2AtanSeries.hi = N3.frac (-2102875946248675785559829032265469662948592427601141142958961988029096477078825996625050732588545195357323246619795937987846015151475970035786443082442376080353) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_bed14c4a189829d4
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((463647609000806116214 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (-2102875946389294949008825876517854761079749568369664267383080084706487903447672356748760296153899313785741184843439518103665954350955273420824477992435506353183 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (6635932549758386090299141723852990599160449667586776079919623502447259754831309363378436406063350840716764666484338610842327993303244518073983323287781998391176544274935069713 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 2).lo + q11EdgeS002G027082E2AtanSeries.lo) = N3.frac (6635932549758386090299141723852990599160449667586776079919623502447259754831309363378436406063350840716764666484338610842327993303244518073983323287781998391176544274935069713) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt18 : ((463647609000806116215 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (-2102875946248675785559829032265469662948592427601141142958961988029096477078825996625050732588545195357323246619795937987846015151475970035786443082442376080353 : Int) * 1000000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (1327186509954359315754294158398845891198911928327761591929207998089718770394742653532453332694173231857615862979226295897604852188724959733002290475517458264033547581644626531 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 2).hi + q11EdgeS002G027082E2AtanSeries.hi) = N3.frac (1327186509954359315754294158398845891198911928327761591929207998089718770394742653532453332694173231857615862979226295897604852188724959733002290475517458264033547581644626531) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS002G027082E2AtanShifted.lo = N3.frac (6635932549758386090299141723852990599160449667586776079919623502447259754831309363378436406063350840716764666484338610842327993303244518073983323287781998391176544274935069713) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0d27e73a4533141a
  have hBridge21 : q11EdgeS002G027082E2AtanShifted.hi = N3.frac (1327186509954359315754294158398845891198911928327761591929207998089718770394742653532453332694173231857615862979226295897604852188724959733002290475517458264033547581644626531) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_15d38cf7f464ac4a
  have hInt22 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (6635932549758386090299141723852990599160449667586776079919623502447259754831309363378436406063350840716764666484338610842327993303244518073983323287781998391176544274935069713 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (6635932549758386090299141723852990599160449667586776079919623502447259754831309363378436406063350840716764666484338610842327993303244518073983323287781998391176544274935069713 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 2).lo + q11EdgeS002G027082E2AtanSeries.lo) = q11EdgeS002G027082E2AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt27 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt28 : (1327186509954359315754294158398845891198911928327761591929207998089718770394742653532453332694173231857615862979226295897604852188724959733002290475517458264033547581644626531 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (1327186509954359315754294158398845891198911928327761591929207998089718770394742653532453332694173231857615862979226295897604852188724959733002290475517458264033547581644626531 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 2).hi + q11EdgeS002G027082E2AtanSeries.hi) = q11EdgeS002G027082E2AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS002G027082E2AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_623a435b949e1696 : q11EdgeS002G027082E2AtanPositive.lo = N3.frac (3305088085737740070240299567174233800186974634458623719648348467244804660442197676989267856845804238439719502220344322984440990903221459348418463920205530564663436364784575901) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G027082E2AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_11aea05a8b45ff97 : q11EdgeS002G027082E2AtanPositive.hi = N3.frac (16525440428702110839747551843978748713036355211291950079873958144707362326074529719068114715066060793432270610167924659947332067499750549032425544351387649517351967219842663407) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G027082E2AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G027082E2AtanPositive_exact : atanP q11EdgeS002G027082E2AtanMagnitude = q11EdgeS002G027082E2AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G027082E2AtanMagnitude q11EdgeS002G027082E2AtanReduced q11EdgeS002G027082E2AtanShifted q11EdgeS002G027082E2AtanPositive
    q11EdgeS002G027082E2AtanReduced_exact q11EdgeS002G027082E2AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G027082E2AtanMagnitude = N3.frac (1958579545964160604489) (946214477550000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (946214477550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 946214477549999999999 rfl
  have hInt7 : (1 : Int) * 946214477550000000000 < (1958579545964160604489 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1012365068414160604488 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G027082E2AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G027082E2AtanShifted.lo = N3.frac (6635932549758386090299141723852990599160449667586776079919623502447259754831309363378436406063350840716764666484338610842327993303244518073983323287781998391176544274935069713) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0d27e73a4533141a
  have hBridge24 : q11EdgeS002G027082E2AtanShifted.hi = N3.frac (1327186509954359315754294158398845891198911928327761591929207998089718770394742653532453332694173231857615862979226295897604852188724959733002290475517458264033547581644626531) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_15d38cf7f464ac4a
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt32 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) - (1327186509954359315754294158398845891198911928327761591929207998089718770394742653532453332694173231857615862979226295897604852188724959733002290475517458264033547581644626531 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (3305088085737740070240299567174233800186974634458623719648348467244804660442197676989267856845804238439719502220344322984440990903221459348418463920205530564663436364784575901 : Int) * 100000000000000000000 * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G027082E2AtanShifted.hi) = N3.frac (3305088085737740070240299567174233800186974634458623719648348467244804660442197676989267856845804238439719502220344322984440990903221459348418463920205530564663436364784575901) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) - (6635932549758386090299141723852990599160449667586776079919623502447259754831309363378436406063350840716764666484338610842327993303244518073983323287781998391176544274935069713 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (16525440428702110839747551843978748713036355211291950079873958144707362326074529719068114715066060793432270610167924659947332067499750549032425544351387649517351967219842663407 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G027082E2AtanShifted.lo) = N3.frac (16525440428702110839747551843978748713036355211291950079873958144707362326074529719068114715066060793432270610167924659947332067499750549032425544351387649517351967219842663407) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G027082E2AtanPositive.lo = N3.frac (3305088085737740070240299567174233800186974634458623719648348467244804660442197676989267856845804238439719502220344322984440990903221459348418463920205530564663436364784575901) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_623a435b949e1696
  have hBridge46 : q11EdgeS002G027082E2AtanPositive.hi = N3.frac (16525440428702110839747551843978748713036355211291950079873958144707362326074529719068114715066060793432270610167924659947332067499750549032425544351387649517351967219842663407) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_11aea05a8b45ff97
  have hInt47 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (3305088085737740070240299567174233800186974634458623719648348467244804660442197676989267856845804238439719502220344322984440990903221459348418463920205530564663436364784575901 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (3305088085737740070240299567174233800186974634458623719648348467244804660442197676989267856845804238439719502220344322984440990903221459348418463920205530564663436364784575901 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G027082E2AtanShifted.hi) = q11EdgeS002G027082E2AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (16525440428702110839747551843978748713036355211291950079873958144707362326074529719068114715066060793432270610167924659947332067499750549032425544351387649517351967219842663407 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (16525440428702110839747551843978748713036355211291950079873958144707362326074529719068114715066060793432270610167924659947332067499750549032425544351387649517351967219842663407 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G027082E2AtanShifted.lo) = q11EdgeS002G027082E2AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G027082E2AtanValue_exact : atanI q11EdgeS002G027082E2AtanArgument = q11EdgeS002G027082E2AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G027082E2AtanArgument q11EdgeS002G027082E2AtanMagnitude q11EdgeS002G027082E2AtanPositive q11EdgeS002G027082E2AtanValue
    q11EdgeS002G027082E2AtanMagnitude_exact q11EdgeS002G027082E2AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G027082E2AtanArgument = N3.frac (1958579545964160604489) (946214477550000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (946214477550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 946214477549999999999 rfl
  have hInt7 : (0 : Int) * 946214477550000000000 ≤ (1958579545964160604489 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1958579545964160604489 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G027082E2AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G027082E2AtanPositive.lo = N3.frac (3305088085737740070240299567174233800186974634458623719648348467244804660442197676989267856845804238439719502220344322984440990903221459348418463920205530564663436364784575901) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_623a435b949e1696
  have hBridge10 : q11EdgeS002G027082E2AtanPositive.hi = N3.frac (16525440428702110839747551843978748713036355211291950079873958144707362326074529719068114715066060793432270610167924659947332067499750549032425544351387649517351967219842663407) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_11aea05a8b45ff97
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1232277294071 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) ≤ (3305088085737740070240299567174233800186974634458623719648348467244804660442197676989267856845804238439719502220344322984440990903221459348418463920205530564663436364784575901 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1789196540168536264894701930042762049801604558684519929662015978392121386899308183943110787860745032415796172225966163413247792037276931534611555681438216634081172486331826176 rfl
  have hInt13 : (3305088085737740070240299567174233800186974634458623719648348467244804660442197676989267856845804238439719502220344322984440990903221459348418463920205530564663436364784575901 : Int) * 1099511627776 < ((1232277294071 : Int)+1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1159801058485097945800180667829222026430368260595677139183481215125685550281663122551227238315662022761437641504552704558956034384911219067132114823830621765918827513668173823 rfl
  have hBridge14 : (rdn q11EdgeS002G027082E2AtanPositive.lo) = N3.frac (1232277294071) 1099511627776 := root129_rdn_cert (1232277294071 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((1232277294073 : Int)-1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) < (16525440428702110839747551843978748713036355211291950079873958144707362326074529719068114715066060793432270610167924659947332067499750549032425544351387649517351967219842663407 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 8945982798117756266973167237227852269480874428373063251318553828236813028683679754000981953831536783936227415782567295162276216698367999387910632933012411005000089241839992831 rfl
  have hInt17 : (16525440428702110839747551843978748713036355211291950079873958144707362326074529719068114715066060793432270610167924659947332067499750549032425544351387649517351967219842663407 : Int) * 1099511627776 ≤ (1232277294073 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 5799005195150414786501245752132068111678989668027922092908932139352221657221176778470708177050498491949941652870027044698742915412572753620807719593331780994999910758160007168 rfl
  have hBridge18 : (rup q11EdgeS002G027082E2AtanPositive.hi) = N3.frac (1232277294073) 1099511627776 := root129_rup_cert (1232277294073 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G027082E2AtanValue.lo = N3.frac (1232277294071) (1099511627776) := rfl
  have hBridge20 : q11EdgeS002G027082E2AtanValue.hi = N3.frac (1232277294073) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1232277294071 : Int) * 1099511627776 = (1232277294071 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G027082E2AtanPositive.lo) = q11EdgeS002G027082E2AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1232277294073 : Int) * 1099511627776 = (1232277294073 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G027082E2AtanPositive.hi) = q11EdgeS002G027082E2AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G027082E2 : EV := ⟨⟨((-555119008873 : Rat) / 1099511627776), ((-138779752215 : Rat) / 274877906944)⟩, ⟨((-461320986941 : Rat) / 549755813888), ((-922641973853 : Rat) / 1099511627776)⟩, ⟨((1232277294071 : Rat) / 1099511627776), ((1232277294073 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS002G027082E2AtU_exact : edge q11EdgeS002G027082E2U q11EdgeS002G027082Y = q11EdgeS002G027082E2 := by
  refine q11Edge082_exact q11EdgeS002G027082E2U q11EdgeS002G027082Y q11EdgeS002G027082E2LogArgument q11EdgeS002G027082E2AtanArgument q11EdgeS002G027082E2LogValue q11EdgeS002G027082E2AtanValue q11EdgeS002G027082E2
    q11EdgeS002G027082E2LogArgument_exact q11EdgeS002G027082E2AtanArgument_exact q11EdgeS002G027082E2LogValue_exact q11EdgeS002G027082E2AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G027082E2U = N3.frac (1958579545964160604489) (5034145872028573805000) := rfl
  have hBridge5 : q11EdgeS002G027082Y = N3.frac (189242895510000000) (1006829174405714761) := rfl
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
  have hInt17 : 0 < (5034145872028573805000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5034145872028573804999 rfl
  have hInt18 : (0 : Int) * 5034145872028573805000 ≤ (1958579545964160604489 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1958579545964160604489 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G027082E2U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1006829174405714761 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1006829174405714760 rfl
  have hInt22 : (0 : Int) * 1006829174405714761 ≤ (189242895510000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 189242895510000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G027082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G027082E2LogValue.lo = N3.frac (-461320986941) (274877906944) := rfl
  have hBridge25 : q11EdgeS002G027082E2LogValue.hi = N3.frac (-922641973853) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (-461320986941 : Int) * (549755813888 : Int) = (-461320986941 : Int) * 2 * 274877906944 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G027082E2LogValue.lo) = N3.frac (-461320986941) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (-922641973853 : Int) * (1099511627776 : Int) = (-922641973853 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G027082E2LogValue.hi) = N3.frac (-922641973853) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G027082E2AtanValue.lo = N3.frac (1232277294071) (1099511627776) := rfl
  have hBridge37 : q11EdgeS002G027082E2AtanValue.hi = N3.frac (1232277294073) (1099511627776) := rfl
  have hInt38 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((-461320986941 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-1011076800829 : Int) * 549755813888 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G027082E2LogValue.lo) - (1 : Rat)) = N3.frac (-1011076800829) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5034145872028573805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (2767550961107984085759652003840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (1958579545964160604489 : Int) * (-1011076800829 : Int) * (2767550961107984085759652003840000 : Int) = (-1980274341502558862277092896321381 : Int) * 5034145872028573805000 * 549755813888 := rfl
  have hBridge47 : (q11EdgeS002G027082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G027082E2LogValue.lo) - (1 : Rat))) = N3.frac (-1980274341502558862277092896321381) (2767550961107984085759652003840000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1006829174405714761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (8648596753462450267998912512 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (189242895510000000 : Int) * (1232277294071 : Int) * (8648596753462450267998912512 : Int) = (1821872837509560902509453125 : Int) * 1006829174405714761 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS002G027082Y * q11EdgeS002G027082E2AtanValue.lo) = N3.frac (1821872837509560902509453125) (8648596753462450267998912512) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (2767550961107984085759652003840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (8648596753462450267998912512 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (2767550961107984085759652003840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-1980274341502558862277092896321381 : Int) * 8648596753462450267998912512 + (1821872837509560902509453125 : Int) * 2767550961107984085759652003840000) * (2767550961107984085759652003840000 : Int) = (-1397275033499499373474067896321381 : Int) * 2767550961107984085759652003840000 * 8648596753462450267998912512 := rfl
  have hBridge57 : ((q11EdgeS002G027082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G027082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS002G027082Y * q11EdgeS002G027082E2AtanValue.lo)) = N3.frac (-1397275033499499373474067896321381) (2767550961107984085759652003840000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((-922641973853 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-2022153601629 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G027082E2LogValue.hi) - (1 : Rat)) = N3.frac (-2022153601629) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5034145872028573805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (5535101922215968171519304007680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (1958579545964160604489 : Int) * (-2022153601629 : Int) * (5535101922215968171519304007680000 : Int) = (-3960548682948318917721225135112581 : Int) * 5034145872028573805000 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS002G027082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G027082E2LogValue.hi) - (1 : Rat))) = N3.frac (-3960548682948318917721225135112581) (5535101922215968171519304007680000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1006829174405714761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (8648596753462450267998912512 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (189242895510000000 : Int) * (1232277294073 : Int) * (8648596753462450267998912512 : Int) = (1821872837512517822751796875 : Int) * 1006829174405714761 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS002G027082Y * q11EdgeS002G027082E2AtanValue.hi) = N3.frac (1821872837512517822751796875) (8648596753462450267998912512) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (5535101922215968171519304007680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (8648596753462450267998912512 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (5535101922215968171519304007680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-3960548682948318917721225135112581 : Int) * 8648596753462450267998912512 + (1821872837512517822751796875 : Int) * 5535101922215968171519304007680000) * (5535101922215968171519304007680000 : Int) = (-2794550066940307511160075135112581 : Int) * 5535101922215968171519304007680000 * 8648596753462450267998912512 := rfl
  have hBridge77 : ((q11EdgeS002G027082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G027082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS002G027082Y * q11EdgeS002G027082E2AtanValue.hi)) = N3.frac (-2794550066940307511160075135112581) (5535101922215968171519304007680000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (2767550961107984085759652003840000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-555119008873 : Int) * 2767550961107984085759652003840000 ≤ (-1397275033499499373474067896321381 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1983209804390504856383564330041344 rfl
  have hInt80 : (-1397275033499499373474067896321381 : Int) * 1099511627776 < ((-555119008873 : Int)+1) * 2767550961107984085759652003840000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 784341156717479229376087673798655 rfl
  have hBridge81 : (rdn ((q11EdgeS002G027082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G027082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS002G027082Y * q11EdgeS002G027082E2AtanValue.lo))) = N3.frac (-555119008873) 1099511627776 := root129_rdn_cert (-555119008873 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (5535101922215968171519304007680000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-555119008860 : Int)-1) * 5535101922215968171519304007680000 < (-2794550066940307511160075135112581 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2076892739704991361769663725830143 rfl
  have hInt84 : (-2794550066940307511160075135112581 : Int) * 1099511627776 ≤ (-555119008860 : Int) * 5535101922215968171519304007680000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3458209182510976809749640281849856 rfl
  have hBridge85 : (rup ((q11EdgeS002G027082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G027082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS002G027082Y * q11EdgeS002G027082E2AtanValue.hi))) = N3.frac (-555119008860) 1099511627776 := root129_rup_cert (-555119008860 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G027082E2.g.lo = N3.frac (-555119008873) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-555119008873 : Int) * 1099511627776 = (-555119008873 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G027082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G027082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS002G027082Y * q11EdgeS002G027082E2AtanValue.lo))) = q11EdgeS002G027082E2.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G027082E2.g.hi = N3.frac (-138779752215) (274877906944) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-555119008860 : Int) * 274877906944 = (-138779752215 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G027082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G027082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS002G027082Y * q11EdgeS002G027082E2AtanValue.hi))) = q11EdgeS002G027082E2.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G027082E2.l.lo = N3.frac (-461320986941) (549755813888) := rfl
  have hInt97 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (-461320986941 : Int) * 549755813888 = (-461320986941 : Int) * 549755813888 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G027082E2LogValue.lo) = q11EdgeS002G027082E2.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G027082E2.l.hi = N3.frac (-922641973853) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (-922641973853 : Int) * 1099511627776 = (-922641973853 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G027082E2LogValue.hi) = q11EdgeS002G027082E2.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G027082E2.a.lo = N3.frac (1232277294071) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1232277294071 : Int) * 1099511627776 = (1232277294071 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS002G027082E2AtanValue.lo = q11EdgeS002G027082E2.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G027082E2.a.hi = N3.frac (1232277294073) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1232277294073 : Int) * 1099511627776 = (1232277294073 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS002G027082E2AtanValue.hi = q11EdgeS002G027082E2.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G027082E2_exact : edge (q11EdgeS002G027082X - 2) q11EdgeS002G027082Y = q11EdgeS002G027082E2 := by
  rw [q11EdgeS002G027082E2U_exact]
  exact q11EdgeS002G027082E2AtU_exact

end Li2Lean.P0.Q11Data
end
