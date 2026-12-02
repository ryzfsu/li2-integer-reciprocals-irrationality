/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S004G024.Coordinates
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
def q11EdgeS004G024082E0U : Rat := ((11898625880817962885449 : Rat) / 5887976825446319005000)
def q11EdgeS004G024082E0LogArgument : Rat := ((164860494203286250586637456922212053895931601 : Rat) / 34668271096992912541193318904224190025000000)
def q11EdgeS004G024082E0AtanArgument : Rat := ((11898625880817962885449 : Rat) / 4825266453950000000000)
theorem q11EdgeS004G024082E0U_exact : q11EdgeS004G024082X = q11EdgeS004G024082E0U := by
  have hBridge1 : q11EdgeS004G024082X = N3.frac (11898625880817962885449) (5887976825446319005000) := rfl
  have hBridge2 : q11EdgeS004G024082E0U = N3.frac (11898625880817962885449) (5887976825446319005000) := rfl
  have hInt3 : (5887976825446319005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5887976825446319005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (11898625880817962885449 : Int) * 5887976825446319005000 = (11898625880817962885449 : Int) * 5887976825446319005000 := rfl
  have hBridge6 : q11EdgeS004G024082X = q11EdgeS004G024082E0U := by simpa only [hBridge1, hBridge2] using N3.eq hInt3 hInt4 hInt5
  exact hBridge6
theorem q11EdgeS004G024082E0LogArgument_exact : q11EdgeS004G024082E0U ^ 2 + q11EdgeS004G024082Y ^ 2 = q11EdgeS004G024082E0LogArgument := by
  have hBridge1 : q11EdgeS004G024082E0U = N3.frac (11898625880817962885449) (5887976825446319005000) := rfl
  have hInt2 : (5887976825446319005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5887976825446319005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (34668271096992912541193318904224190025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (11898625880817962885449 : Int) * (11898625880817962885449 : Int) * (34668271096992912541193318904224190025000000 : Int) = (141577297851671043116034956922212053895931601 : Int) * 5887976825446319005000 * 5887976825446319005000 := rfl
  have hBridge6 : (q11EdgeS004G024082E0U * q11EdgeS004G024082E0U) = N3.frac (141577297851671043116034956922212053895931601) (34668271096992912541193318904224190025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G024082E0U ^ 2) = (q11EdgeS004G024082E0U * q11EdgeS004G024082E0U) := pow_two q11EdgeS004G024082E0U
  have hBridge8 : (q11EdgeS004G024082E0U ^ 2) = N3.frac (141577297851671043116034956922212053895931601) (34668271096992912541193318904224190025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G024082Y = N3.frac (965053290790000000) (1177595365089263801) := rfl
  have hInt10 : (1177595365089263801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1177595365089263801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1386730843879716501647732756168967601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (965053290790000000 : Int) * (965053290790000000 : Int) * (1386730843879716501647732756168967601 : Int) = (931327854064608298824100000000000000 : Int) * 1177595365089263801 * 1177595365089263801 := rfl
  have hBridge14 : (q11EdgeS004G024082Y * q11EdgeS004G024082Y) = N3.frac (931327854064608298824100000000000000) (1386730843879716501647732756168967601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS004G024082Y ^ 2) = (q11EdgeS004G024082Y * q11EdgeS004G024082Y) := pow_two q11EdgeS004G024082Y
  have hBridge16 : (q11EdgeS004G024082Y ^ 2) = N3.frac (931327854064608298824100000000000000) (1386730843879716501647732756168967601) := hBridge15.trans hBridge14
  have hInt17 : (34668271096992912541193318904224190025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1386730843879716501647732756168967601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (34668271096992912541193318904224190025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((141577297851671043116034956922212053895931601 : Int) * 1386730843879716501647732756168967601 + (931327854064608298824100000000000000 : Int) * 34668271096992912541193318904224190025000000) * (34668271096992912541193318904224190025000000 : Int) = (164860494203286250586637456922212053895931601 : Int) * 34668271096992912541193318904224190025000000 * 1386730843879716501647732756168967601 := rfl
  have hBridge21 : ((q11EdgeS004G024082E0U ^ 2) + (q11EdgeS004G024082Y ^ 2)) = N3.frac (164860494203286250586637456922212053895931601) (34668271096992912541193318904224190025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G024082E0LogArgument = N3.frac (164860494203286250586637456922212053895931601) (34668271096992912541193318904224190025000000) := rfl
  have hInt23 : (34668271096992912541193318904224190025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (34668271096992912541193318904224190025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (164860494203286250586637456922212053895931601 : Int) * 34668271096992912541193318904224190025000000 = (164860494203286250586637456922212053895931601 : Int) * 34668271096992912541193318904224190025000000 := rfl
  have hBridge26 : ((q11EdgeS004G024082E0U ^ 2) + (q11EdgeS004G024082Y ^ 2)) = q11EdgeS004G024082E0LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G024082E0AtanArgument_exact : q11EdgeS004G024082E0U / q11EdgeS004G024082Y = q11EdgeS004G024082E0AtanArgument := by
  have hBridge1 : q11EdgeS004G024082E0U = N3.frac (11898625880817962885449) (5887976825446319005000) := rfl
  have hBridge2 : q11EdgeS004G024082Y = N3.frac (965053290790000000) (1177595365089263801) := rfl
  have hInt3 : (5887976825446319005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1177595365089263801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (4825266453950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (965053290790000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (11898625880817962885449 : Int) * 1177595365089263801 * (4825266453950000000000 : Int) = (11898625880817962885449 : Int) * 5887976825446319005000 * (965053290790000000 : Int) := rfl
  have hBridge8 : (q11EdgeS004G024082E0U / q11EdgeS004G024082Y) = N3.frac (11898625880817962885449) (4825266453950000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G024082E0AtanArgument = N3.frac (11898625880817962885449) (4825266453950000000000) := rfl
  have hInt10 : (4825266453950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (4825266453950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (11898625880817962885449 : Int) * 4825266453950000000000 = (11898625880817962885449 : Int) * 4825266453950000000000 := rfl
  have hBridge13 : (q11EdgeS004G024082E0U / q11EdgeS004G024082Y) = q11EdgeS004G024082E0AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G024082E0LogK : Int := 2
def q11EdgeS004G024082E0LogDown : Rat := ((1307146452661 : Rat) / 1099511627776)
def q11EdgeS004G024082E0LogUp : Rat := ((653573226331 : Rat) / 549755813888)
def q11EdgeS004G024082E0LogY : Rat := ((207634824885 : Rat) / 2406658080437)
theorem q11EdgeS004G024082E0LogK_exact : logRed q11EdgeS004G024082E0LogArgument = q11EdgeS004G024082E0LogK := by
  have hBridge1 : q11EdgeS004G024082E0LogArgument = N3.frac (164860494203286250586637456922212053895931601) (34668271096992912541193318904224190025000000) := rfl
  have hInt2 : (34668271096992912541193318904224190025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (3893022017663788792280499928640063011628401 : Int) * 164860494203286250586637456922212053895931601 + (-18512764365454506243904559653727686608405517 : Int) * 34668271096992912541193318904224190025000000 = 1 := rfl
  have hBridge4 : q11EdgeS004G024082E0LogArgument.num = (164860494203286250586637456922212053895931601 : Int) ∧ q11EdgeS004G024082E0LogArgument.den = (34668271096992912541193318904224190025000000 : Nat) := N3.canonical hInt2 (3893022017663788792280499928640063011628401) (-18512764365454506243904559653727686608405517) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 146 ≤ 164860494203286250586637456922212053895931601 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (164860494203286250586637456922212053895931601 : Nat) < 2 ^ (146 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 164860494203286250586637456922212053895931601 = 146 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 34668271096992912541193318904224190025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (34668271096992912541193318904224190025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 34668271096992912541193318904224190025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (34668271096992912541193318904224190025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (138673084387971650164773275616896760100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (164860494203286250586637456922212053895931601 : Int) * 1 * (138673084387971650164773275616896760100000000 : Int) = (164860494203286250586637456922212053895931601 : Int) * 34668271096992912541193318904224190025000000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS004G024082E0LogArgument / pow2z (2 : Int)) = N3.frac (164860494203286250586637456922212053895931601) (138673084387971650164773275616896760100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (138673084387971650164773275616896760100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 138673084387971650164773275616896760099999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (164860494203286250586637456922212053895931601 : Int) * 3 ≤ (4 : Int) * 138673084387971650164773275616896760100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 60110854942027848899180731700950878712205197 rfl
  have hBridge42 : (q11EdgeS004G024082E0LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (138673084387971650164773275616896760100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 138673084387971650164773275616896760099999999 rfl
  have hInt45 : (2 : Int) * 138673084387971650164773275616896760100000000 ≤ (164860494203286250586637456922212053895931601 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 217235313833915451430365819532842641487794803 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS004G024082E0LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (146 : Int) - 144 = 2 := rfl
  have he : (Nat.log2 q11EdgeS004G024082E0LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G024082E0LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 164860494203286250586637456922212053895931601 : Int) - (Nat.log2 34668271096992912541193318904224190025000000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS004G024082E0LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS004G024082E0LogDown_exact : rdn (q11EdgeS004G024082E0LogArgument / pow2z q11EdgeS004G024082E0LogK) = q11EdgeS004G024082E0LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G024082E0LogK = pow2z (2 : Int) := by simp only [q11EdgeS004G024082E0LogK]
  have hBridge8 : pow2z q11EdgeS004G024082E0LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G024082E0LogArgument = N3.frac (164860494203286250586637456922212053895931601) (34668271096992912541193318904224190025000000) := rfl
  have hInt10 : (34668271096992912541193318904224190025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (138673084387971650164773275616896760100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (164860494203286250586637456922212053895931601 : Int) * 1 * (138673084387971650164773275616896760100000000 : Int) = (164860494203286250586637456922212053895931601 : Int) * 34668271096992912541193318904224190025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS004G024082E0LogArgument / pow2z q11EdgeS004G024082E0LogK) = N3.frac (164860494203286250586637456922212053895931601) (138673084387971650164773275616896760100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (138673084387971650164773275616896760100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1307146452661 : Int) * 138673084387971650164773275616896760100000000 ≤ (164860494203286250586637456922212053895931601 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 114434861075721808954607991985073493367749376 rfl
  have hInt18 : (164860494203286250586637456922212053895931601 : Int) * 1099511627776 < ((1307146452661 : Int)+1) * 138673084387971650164773275616896760100000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 24238223312249841210165283631823266732250623 rfl
  have hBridge19 : (rdn (q11EdgeS004G024082E0LogArgument / pow2z q11EdgeS004G024082E0LogK)) = N3.frac (1307146452661) 1099511627776 := root129_rdn_cert (1307146452661 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G024082E0LogDown = N3.frac (1307146452661) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1307146452661 : Int) * 1099511627776 = (1307146452661 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS004G024082E0LogArgument / pow2z q11EdgeS004G024082E0LogK)) = q11EdgeS004G024082E0LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G024082E0LogUp_exact : rup (q11EdgeS004G024082E0LogArgument / pow2z q11EdgeS004G024082E0LogK) = q11EdgeS004G024082E0LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G024082E0LogK = pow2z (2 : Int) := by simp only [q11EdgeS004G024082E0LogK]
  have hBridge8 : pow2z q11EdgeS004G024082E0LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G024082E0LogArgument = N3.frac (164860494203286250586637456922212053895931601) (34668271096992912541193318904224190025000000) := rfl
  have hInt10 : (34668271096992912541193318904224190025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (138673084387971650164773275616896760100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (164860494203286250586637456922212053895931601 : Int) * 1 * (138673084387971650164773275616896760100000000 : Int) = (164860494203286250586637456922212053895931601 : Int) * 34668271096992912541193318904224190025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS004G024082E0LogArgument / pow2z q11EdgeS004G024082E0LogK) = N3.frac (164860494203286250586637456922212053895931601) (138673084387971650164773275616896760100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (138673084387971650164773275616896760100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1307146452662 : Int)-1) * 138673084387971650164773275616896760100000000 < (164860494203286250586637456922212053895931601 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 114434861075721808954607991985073493367749375 rfl
  have hInt18 : (164860494203286250586637456922212053895931601 : Int) * 1099511627776 ≤ (1307146452662 : Int) * 138673084387971650164773275616896760100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 24238223312249841210165283631823266732250624 rfl
  have hBridge19 : (rup (q11EdgeS004G024082E0LogArgument / pow2z q11EdgeS004G024082E0LogK)) = N3.frac (1307146452662) 1099511627776 := root129_rup_cert (1307146452662 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G024082E0LogUp = N3.frac (653573226331) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1307146452662 : Int) * 549755813888 = (653573226331 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS004G024082E0LogArgument / pow2z q11EdgeS004G024082E0LogK)) = q11EdgeS004G024082E0LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G024082E0LogY_exact : logCoordinate q11EdgeS004G024082E0LogDown = q11EdgeS004G024082E0LogY := by
  have hBridge1 : q11EdgeS004G024082E0LogDown = N3.frac (1307146452661) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1307146452661 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (207634824885 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS004G024082E0LogDown - (1 : Rat)) = N3.frac (207634824885) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1307146452661 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2406658080437 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS004G024082E0LogDown + (1 : Rat)) = N3.frac (2406658080437) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2406658080437 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2406658080437 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (207634824885 : Int) * 1099511627776 * (2406658080437 : Int) = (207634824885 : Int) * 1099511627776 * (2406658080437 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G024082E0LogDown - (1 : Rat)) / (q11EdgeS004G024082E0LogDown + (1 : Rat))) = N3.frac (207634824885) (2406658080437) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G024082E0LogDown = ((q11EdgeS004G024082E0LogDown - (1 : Rat)) / (q11EdgeS004G024082E0LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G024082E0LogDown = N3.frac (207634824885) (2406658080437) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G024082E0LogY = N3.frac (207634824885) (2406658080437) := rfl
  have hInt23 : (2406658080437 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2406658080437 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (207634824885 : Int) * 2406658080437 = (207634824885 : Int) * 2406658080437 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G024082E0LogDown = q11EdgeS004G024082E0LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G024082E0LogH0 : Rat := ((503171105687261441356174181404382021445566430417392328175713470889261076198978351523244558751626658880393498028043350518617148 : Rat) / 501920182637286383206826851537940038929878754698980819653558964394265868147364841502927955480417374958100807012623436765490373)
def q11EdgeS004G024082E0LogH1 : Rat := ((87046528941551482603674132626116959965115388244262912023821049131323392089935379635832936816736469197 : Rat) / 259972330421888429001070531193296653652589558666471420534943065460206837574645546938124975902587209351)
def q11EdgeS004G024082E0LogH2 : Rat := ((15041576882797692075021422600560746286348092280803009682151767470407912751968 : Rat) / 74807835680019104542708193845552978153710376856539316793797660463954498535465)
def q11EdgeS004G024082E0LogH3 : Rat := ((371169686258893772941569875520654558226000855419271 : Rat) / 2583142107491404806618974682808597711329423199159997)
def q11EdgeS004G024082E0LogH4 : Rat := ((64100044262004982720589684 : Rat) / 573408308497137850648985931)
def q11EdgeS004G024082E0LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G024082E0LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G024082E0LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G024082E0LogP1 : Rat := ((43112220505024615263225 : Rat) / 5792003116132705562110969)
def q11EdgeS004G024082E0LogP2 : Rat := ((1858663556873864892336890240768433636037400625 : Rat) / 33547300097290971514532138737773996251031470118961)
def q11EdgeS004G024082E0LogP3 : Rat := ((80131113108599423202705261748439210398957778792246820087329154515625 : Rat) / 194306066701348323487553750248189553646000978848154069594279637568712983209)
def q11EdgeS004G024082E0LogP4 : Rat := ((3454630217651006793272522979835670840857987136373238994980630344058460292516243806750390625 : Rat) / 1125421343817698826844461173996955210617270816737971517467285997663233063093703666398809419491719521)
def q11EdgeS004G024082E0LogP5 : Rat := ((148936779706691384638970479837757776267976821218768761970875014846649639411442525605851945958776202522105947265625 : Rat) / 6518443930354368613075673396596623882206217593493257398098168368756699586329413526012051369875550324131179311852252425525849)
def q11EdgeS004G024082E0LogP6 : Rat := ((6420995288023154316575429189677797855197683649569148618286720786250228473058874647937061804402850131329722486711474353413906328369140625 : Rat) / 37754847556948823757013409207346811038066627516824696835997995692089069494651910850695923123366475594962836671289812036484914602697687536480315937681)
theorem q11EdgeS004G024082E0LogH6_exact : hsum (q11EdgeS004G024082E0LogY ^ 2) 6 0 = q11EdgeS004G024082E0LogH6 := by
  have hBridge1 : q11EdgeS004G024082E0LogY = N3.frac (207634824885) (2406658080437) := rfl
  have hInt2 : (2406658080437 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2406658080437 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5792003116132705562110969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (207634824885 : Int) * (207634824885 : Int) * (5792003116132705562110969 : Int) = (43112220505024615263225 : Int) * 2406658080437 * 2406658080437 := rfl
  have hBridge6 : (q11EdgeS004G024082E0LogY * q11EdgeS004G024082E0LogY) = N3.frac (43112220505024615263225) (5792003116132705562110969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G024082E0LogY ^ 2) = (q11EdgeS004G024082E0LogY * q11EdgeS004G024082E0LogY) := pow_two q11EdgeS004G024082E0LogY
  have hBridge8 : (q11EdgeS004G024082E0LogY ^ 2) = N3.frac (43112220505024615263225) (5792003116132705562110969) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G024082E0LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G024082E0LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G024082E0LogH5_exact : hsum (q11EdgeS004G024082E0LogY ^ 2) 5 1 = q11EdgeS004G024082E0LogH5 := by
  have hBridge1 : q11EdgeS004G024082E0LogY = N3.frac (207634824885) (2406658080437) := rfl
  have hInt2 : (2406658080437 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2406658080437 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5792003116132705562110969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (207634824885 : Int) * (207634824885 : Int) * (5792003116132705562110969 : Int) = (43112220505024615263225 : Int) * 2406658080437 * 2406658080437 := rfl
  have hBridge6 : (q11EdgeS004G024082E0LogY * q11EdgeS004G024082E0LogY) = N3.frac (43112220505024615263225) (5792003116132705562110969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G024082E0LogY ^ 2) = (q11EdgeS004G024082E0LogY * q11EdgeS004G024082E0LogY) := pow_two q11EdgeS004G024082E0LogY
  have hBridge8 : (q11EdgeS004G024082E0LogY ^ 2) = N3.frac (43112220505024615263225) (5792003116132705562110969) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G024082E0LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G024082E0LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (5792003116132705562110969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (43112220505024615263225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 5792003116132705562110969 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G024082E0LogY ^ 2) * q11EdgeS004G024082E0LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G024082E0LogY ^ 2) * q11EdgeS004G024082E0LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G024082E0LogY ^ 2) * q11EdgeS004G024082E0LogH6)) = q11EdgeS004G024082E0LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G024082E0LogY ^ 2) 5 0 q11EdgeS004G024082E0LogH6 q11EdgeS004G024082E0LogH5 q11EdgeS004G024082E0LogH6_exact hBridge32
theorem q11EdgeS004G024082E0LogH4_exact : hsum (q11EdgeS004G024082E0LogY ^ 2) 4 2 = q11EdgeS004G024082E0LogH4 := by
  have hBridge1 : q11EdgeS004G024082E0LogY = N3.frac (207634824885) (2406658080437) := rfl
  have hInt2 : (2406658080437 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2406658080437 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5792003116132705562110969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (207634824885 : Int) * (207634824885 : Int) * (5792003116132705562110969 : Int) = (43112220505024615263225 : Int) * 2406658080437 * 2406658080437 := rfl
  have hBridge6 : (q11EdgeS004G024082E0LogY * q11EdgeS004G024082E0LogY) = N3.frac (43112220505024615263225) (5792003116132705562110969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G024082E0LogY ^ 2) = (q11EdgeS004G024082E0LogY * q11EdgeS004G024082E0LogY) := pow_two q11EdgeS004G024082E0LogY
  have hBridge8 : (q11EdgeS004G024082E0LogY ^ 2) = N3.frac (43112220505024615263225) (5792003116132705562110969) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G024082E0LogH4 = N3.frac (64100044262004982720589684) (573408308497137850648985931) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G024082E0LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (5792003116132705562110969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (63712034277459761183220659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (43112220505024615263225 : Int) * (1 : Int) * (63712034277459761183220659 : Int) = (43112220505024615263225 : Int) * 5792003116132705562110969 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G024082E0LogY ^ 2) * q11EdgeS004G024082E0LogH5) = N3.frac (43112220505024615263225) (63712034277459761183220659) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (63712034277459761183220659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (573408308497137850648985931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 63712034277459761183220659 + (43112220505024615263225 : Int) * 9) * (573408308497137850648985931 : Int) = (64100044262004982720589684 : Int) * 9 * 63712034277459761183220659 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G024082E0LogY ^ 2) * q11EdgeS004G024082E0LogH5)) = N3.frac (64100044262004982720589684) (573408308497137850648985931) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (573408308497137850648985931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (573408308497137850648985931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (64100044262004982720589684 : Int) * 573408308497137850648985931 = (64100044262004982720589684 : Int) * 573408308497137850648985931 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G024082E0LogY ^ 2) * q11EdgeS004G024082E0LogH5)) = q11EdgeS004G024082E0LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G024082E0LogY ^ 2) 4 1 q11EdgeS004G024082E0LogH5 q11EdgeS004G024082E0LogH4 q11EdgeS004G024082E0LogH5_exact hBridge32
theorem q11EdgeS004G024082E0LogH3_exact : hsum (q11EdgeS004G024082E0LogY ^ 2) 3 3 = q11EdgeS004G024082E0LogH3 := by
  have hBridge1 : q11EdgeS004G024082E0LogY = N3.frac (207634824885) (2406658080437) := rfl
  have hInt2 : (2406658080437 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2406658080437 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5792003116132705562110969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (207634824885 : Int) * (207634824885 : Int) * (5792003116132705562110969 : Int) = (43112220505024615263225 : Int) * 2406658080437 * 2406658080437 := rfl
  have hBridge6 : (q11EdgeS004G024082E0LogY * q11EdgeS004G024082E0LogY) = N3.frac (43112220505024615263225) (5792003116132705562110969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G024082E0LogY ^ 2) = (q11EdgeS004G024082E0LogY * q11EdgeS004G024082E0LogY) := pow_two q11EdgeS004G024082E0LogY
  have hBridge8 : (q11EdgeS004G024082E0LogY ^ 2) = N3.frac (43112220505024615263225) (5792003116132705562110969) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G024082E0LogH3 = N3.frac (371169686258893772941569875520654558226000855419271) (2583142107491404806618974682808597711329423199159997) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G024082E0LogH4 = N3.frac (64100044262004982720589684) (573408308497137850648985931) := rfl
  have hInt19 : (5792003116132705562110969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (573408308497137850648985931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (369020301070200686659853526115513958761346171308571 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (43112220505024615263225 : Int) * (64100044262004982720589684 : Int) * (369020301070200686659853526115513958761346171308571 : Int) = (307055026956155183102335629305799923522097730100 : Int) * 5792003116132705562110969 * 573408308497137850648985931 := rfl
  have hBridge23 : ((q11EdgeS004G024082E0LogY ^ 2) * q11EdgeS004G024082E0LogH4) = N3.frac (307055026956155183102335629305799923522097730100) (369020301070200686659853526115513958761346171308571) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (369020301070200686659853526115513958761346171308571 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2583142107491404806618974682808597711329423199159997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 369020301070200686659853526115513958761346171308571 + (307055026956155183102335629305799923522097730100 : Int) * 7) * (2583142107491404806618974682808597711329423199159997 : Int) = (371169686258893772941569875520654558226000855419271 : Int) * 7 * 369020301070200686659853526115513958761346171308571 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G024082E0LogY ^ 2) * q11EdgeS004G024082E0LogH4)) = N3.frac (371169686258893772941569875520654558226000855419271) (2583142107491404806618974682808597711329423199159997) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2583142107491404806618974682808597711329423199159997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2583142107491404806618974682808597711329423199159997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (371169686258893772941569875520654558226000855419271 : Int) * 2583142107491404806618974682808597711329423199159997 = (371169686258893772941569875520654558226000855419271 : Int) * 2583142107491404806618974682808597711329423199159997 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G024082E0LogY ^ 2) * q11EdgeS004G024082E0LogH4)) = q11EdgeS004G024082E0LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G024082E0LogY ^ 2) 3 2 q11EdgeS004G024082E0LogH4 q11EdgeS004G024082E0LogH3 q11EdgeS004G024082E0LogH4_exact hBridge32
theorem q11EdgeS004G024082E0LogH2_exact : hsum (q11EdgeS004G024082E0LogY ^ 2) 2 4 = q11EdgeS004G024082E0LogH2 := by
  have hBridge1 : q11EdgeS004G024082E0LogY = N3.frac (207634824885) (2406658080437) := rfl
  have hInt2 : (2406658080437 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2406658080437 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5792003116132705562110969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (207634824885 : Int) * (207634824885 : Int) * (5792003116132705562110969 : Int) = (43112220505024615263225 : Int) * 2406658080437 * 2406658080437 := rfl
  have hBridge6 : (q11EdgeS004G024082E0LogY * q11EdgeS004G024082E0LogY) = N3.frac (43112220505024615263225) (5792003116132705562110969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G024082E0LogY ^ 2) = (q11EdgeS004G024082E0LogY * q11EdgeS004G024082E0LogY) := pow_two q11EdgeS004G024082E0LogY
  have hBridge8 : (q11EdgeS004G024082E0LogY ^ 2) = N3.frac (43112220505024615263225) (5792003116132705562110969) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G024082E0LogH2 = N3.frac (15041576882797692075021422600560746286348092280803009682151767470407912751968) (74807835680019104542708193845552978153710376856539316793797660463954498535465) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G024082E0LogH3 = N3.frac (371169686258893772941569875520654558226000855419271) (2583142107491404806618974682808597711329423199159997) := rfl
  have hInt19 : (5792003116132705562110969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2583142107491404806618974682808597711329423199159997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (14961567136003820908541638769110595630742075371307863358759532092790899707093 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (43112220505024615263225 : Int) * (371169686258893772941569875520654558226000855419271 : Int) * (14961567136003820908541638769110595630742075371307863358759532092790899707093 : Int) = (16001949358774233295956766290030131121203381899029264678447075523402608975 : Int) * 5792003116132705562110969 * 2583142107491404806618974682808597711329423199159997 := rfl
  have hBridge23 : ((q11EdgeS004G024082E0LogY ^ 2) * q11EdgeS004G024082E0LogH3) = N3.frac (16001949358774233295956766290030131121203381899029264678447075523402608975) (14961567136003820908541638769110595630742075371307863358759532092790899707093) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (14961567136003820908541638769110595630742075371307863358759532092790899707093 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (74807835680019104542708193845552978153710376856539316793797660463954498535465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 14961567136003820908541638769110595630742075371307863358759532092790899707093 + (16001949358774233295956766290030131121203381899029264678447075523402608975 : Int) * 5) * (74807835680019104542708193845552978153710376856539316793797660463954498535465 : Int) = (15041576882797692075021422600560746286348092280803009682151767470407912751968 : Int) * 5 * 14961567136003820908541638769110595630742075371307863358759532092790899707093 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G024082E0LogY ^ 2) * q11EdgeS004G024082E0LogH3)) = N3.frac (15041576882797692075021422600560746286348092280803009682151767470407912751968) (74807835680019104542708193845552978153710376856539316793797660463954498535465) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (74807835680019104542708193845552978153710376856539316793797660463954498535465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (74807835680019104542708193845552978153710376856539316793797660463954498535465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (15041576882797692075021422600560746286348092280803009682151767470407912751968 : Int) * 74807835680019104542708193845552978153710376856539316793797660463954498535465 = (15041576882797692075021422600560746286348092280803009682151767470407912751968 : Int) * 74807835680019104542708193845552978153710376856539316793797660463954498535465 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G024082E0LogY ^ 2) * q11EdgeS004G024082E0LogH3)) = q11EdgeS004G024082E0LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G024082E0LogY ^ 2) 2 3 q11EdgeS004G024082E0LogH3 q11EdgeS004G024082E0LogH2 q11EdgeS004G024082E0LogH3_exact hBridge32
theorem q11EdgeS004G024082E0LogH1_exact : hsum (q11EdgeS004G024082E0LogY ^ 2) 1 5 = q11EdgeS004G024082E0LogH1 := by
  have hBridge1 : q11EdgeS004G024082E0LogY = N3.frac (207634824885) (2406658080437) := rfl
  have hInt2 : (2406658080437 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2406658080437 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5792003116132705562110969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (207634824885 : Int) * (207634824885 : Int) * (5792003116132705562110969 : Int) = (43112220505024615263225 : Int) * 2406658080437 * 2406658080437 := rfl
  have hBridge6 : (q11EdgeS004G024082E0LogY * q11EdgeS004G024082E0LogY) = N3.frac (43112220505024615263225) (5792003116132705562110969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G024082E0LogY ^ 2) = (q11EdgeS004G024082E0LogY * q11EdgeS004G024082E0LogY) := pow_two q11EdgeS004G024082E0LogY
  have hBridge8 : (q11EdgeS004G024082E0LogY ^ 2) = N3.frac (43112220505024615263225) (5792003116132705562110969) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G024082E0LogH1 = N3.frac (87046528941551482603674132626116959965115388244262912023821049131323392089935379635832936816736469197) (259972330421888429001070531193296653652589558666471420534943065460206837574645546938124975902587209351) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G024082E0LogH2 = N3.frac (15041576882797692075021422600560746286348092280803009682151767470407912751968) (74807835680019104542708193845552978153710376856539316793797660463954498535465) := rfl
  have hInt19 : (5792003116132705562110969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (74807835680019104542708193845552978153710376856539316793797660463954498535465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (86657443473962809667023510397765551217529852888823806844981021820068945858215182312708325300862403117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (43112220505024615263225 : Int) * (15041576882797692075021422600560746286348092280803009682151767470407912751968 : Int) * (86657443473962809667023510397765551217529852888823806844981021820068945858215182312708325300862403117 : Int) = (129695155862890978883540742783802915861845118479701726280009103751482077240065774374870505291355360 : Int) * 5792003116132705562110969 * 74807835680019104542708193845552978153710376856539316793797660463954498535465 := rfl
  have hBridge23 : ((q11EdgeS004G024082E0LogY ^ 2) * q11EdgeS004G024082E0LogH2) = N3.frac (129695155862890978883540742783802915861845118479701726280009103751482077240065774374870505291355360) (86657443473962809667023510397765551217529852888823806844981021820068945858215182312708325300862403117) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (86657443473962809667023510397765551217529852888823806844981021820068945858215182312708325300862403117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (259972330421888429001070531193296653652589558666471420534943065460206837574645546938124975902587209351 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 86657443473962809667023510397765551217529852888823806844981021820068945858215182312708325300862403117 + (129695155862890978883540742783802915861845118479701726280009103751482077240065774374870505291355360 : Int) * 3) * (259972330421888429001070531193296653652589558666471420534943065460206837574645546938124975902587209351 : Int) = (87046528941551482603674132626116959965115388244262912023821049131323392089935379635832936816736469197 : Int) * 3 * 86657443473962809667023510397765551217529852888823806844981021820068945858215182312708325300862403117 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G024082E0LogY ^ 2) * q11EdgeS004G024082E0LogH2)) = N3.frac (87046528941551482603674132626116959965115388244262912023821049131323392089935379635832936816736469197) (259972330421888429001070531193296653652589558666471420534943065460206837574645546938124975902587209351) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (259972330421888429001070531193296653652589558666471420534943065460206837574645546938124975902587209351 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (259972330421888429001070531193296653652589558666471420534943065460206837574645546938124975902587209351 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (87046528941551482603674132626116959965115388244262912023821049131323392089935379635832936816736469197 : Int) * 259972330421888429001070531193296653652589558666471420534943065460206837574645546938124975902587209351 = (87046528941551482603674132626116959965115388244262912023821049131323392089935379635832936816736469197 : Int) * 259972330421888429001070531193296653652589558666471420534943065460206837574645546938124975902587209351 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G024082E0LogY ^ 2) * q11EdgeS004G024082E0LogH2)) = q11EdgeS004G024082E0LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G024082E0LogY ^ 2) 1 4 q11EdgeS004G024082E0LogH2 q11EdgeS004G024082E0LogH1 q11EdgeS004G024082E0LogH2_exact hBridge32
theorem q11EdgeS004G024082E0LogH0_exact : hsum (q11EdgeS004G024082E0LogY ^ 2) 0 6 = q11EdgeS004G024082E0LogH0 := by
  have hBridge1 : q11EdgeS004G024082E0LogY = N3.frac (207634824885) (2406658080437) := rfl
  have hInt2 : (2406658080437 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2406658080437 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5792003116132705562110969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (207634824885 : Int) * (207634824885 : Int) * (5792003116132705562110969 : Int) = (43112220505024615263225 : Int) * 2406658080437 * 2406658080437 := rfl
  have hBridge6 : (q11EdgeS004G024082E0LogY * q11EdgeS004G024082E0LogY) = N3.frac (43112220505024615263225) (5792003116132705562110969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G024082E0LogY ^ 2) = (q11EdgeS004G024082E0LogY * q11EdgeS004G024082E0LogY) := pow_two q11EdgeS004G024082E0LogY
  have hBridge8 : (q11EdgeS004G024082E0LogY ^ 2) = N3.frac (43112220505024615263225) (5792003116132705562110969) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G024082E0LogH0 = N3.frac (503171105687261441356174181404382021445566430417392328175713470889261076198978351523244558751626658880393498028043350518617148) (501920182637286383206826851537940038929878754698980819653558964394265868147364841502927955480417374958100807012623436765490373) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G024082E0LogH1 = N3.frac (87046528941551482603674132626116959965115388244262912023821049131323392089935379635832936816736469197) (259972330421888429001070531193296653652589558666471420534943065460206837574645546938124975902587209351) := rfl
  have hInt19 : (5792003116132705562110969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (259972330421888429001070531193296653652589558666471420534943065460206837574645546938124975902587209351 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (501920182637286383206826851537940038929878754698980819653558964394265868147364841502927955480417374958100807012623436765490373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (43112220505024615263225 : Int) * (87046528941551482603674132626116959965115388244262912023821049131323392089935379635832936816736469197 : Int) * (501920182637286383206826851537940038929878754698980819653558964394265868147364841502927955480417374958100807012623436765490373 : Int) = (1250923049975058149347329866441982515687675718411508522154506494995208051613510020316603271209283922292691015419913753126775 : Int) * 5792003116132705562110969 * 259972330421888429001070531193296653652589558666471420534943065460206837574645546938124975902587209351 := rfl
  have hBridge23 : ((q11EdgeS004G024082E0LogY ^ 2) * q11EdgeS004G024082E0LogH1) = N3.frac (1250923049975058149347329866441982515687675718411508522154506494995208051613510020316603271209283922292691015419913753126775) (501920182637286383206826851537940038929878754698980819653558964394265868147364841502927955480417374958100807012623436765490373) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (501920182637286383206826851537940038929878754698980819653558964394265868147364841502927955480417374958100807012623436765490373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (501920182637286383206826851537940038929878754698980819653558964394265868147364841502927955480417374958100807012623436765490373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 501920182637286383206826851537940038929878754698980819653558964394265868147364841502927955480417374958100807012623436765490373 + (1250923049975058149347329866441982515687675718411508522154506494995208051613510020316603271209283922292691015419913753126775 : Int) * 1) * (501920182637286383206826851537940038929878754698980819653558964394265868147364841502927955480417374958100807012623436765490373 : Int) = (503171105687261441356174181404382021445566430417392328175713470889261076198978351523244558751626658880393498028043350518617148 : Int) * 1 * 501920182637286383206826851537940038929878754698980819653558964394265868147364841502927955480417374958100807012623436765490373 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G024082E0LogY ^ 2) * q11EdgeS004G024082E0LogH1)) = N3.frac (503171105687261441356174181404382021445566430417392328175713470889261076198978351523244558751626658880393498028043350518617148) (501920182637286383206826851537940038929878754698980819653558964394265868147364841502927955480417374958100807012623436765490373) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (501920182637286383206826851537940038929878754698980819653558964394265868147364841502927955480417374958100807012623436765490373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (501920182637286383206826851537940038929878754698980819653558964394265868147364841502927955480417374958100807012623436765490373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (503171105687261441356174181404382021445566430417392328175713470889261076198978351523244558751626658880393498028043350518617148 : Int) * 501920182637286383206826851537940038929878754698980819653558964394265868147364841502927955480417374958100807012623436765490373 = (503171105687261441356174181404382021445566430417392328175713470889261076198978351523244558751626658880393498028043350518617148 : Int) * 501920182637286383206826851537940038929878754698980819653558964394265868147364841502927955480417374958100807012623436765490373 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G024082E0LogY ^ 2) * q11EdgeS004G024082E0LogH1)) = q11EdgeS004G024082E0LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G024082E0LogY ^ 2) 0 5 q11EdgeS004G024082E0LogH1 q11EdgeS004G024082E0LogH0 q11EdgeS004G024082E0LogH1_exact hBridge32
theorem q11EdgeS004G024082E0LogP0_exact : (q11EdgeS004G024082E0LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G024082E0LogP0 := by
  have hBridge1 : q11EdgeS004G024082E0LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G024082E0LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G024082E0LogP1_exact : (q11EdgeS004G024082E0LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G024082E0LogP1 := by
  have hBridge1 : q11EdgeS004G024082E0LogP1 = N3.frac (43112220505024615263225) (5792003116132705562110969) := rfl
  have hBridge2 : q11EdgeS004G024082E0LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G024082E0LogY = N3.frac (207634824885) (2406658080437) := rfl
  have hInt4 : (2406658080437 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2406658080437 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5792003116132705562110969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (207634824885 : Int) * (207634824885 : Int) * (5792003116132705562110969 : Int) = (43112220505024615263225 : Int) * 2406658080437 * 2406658080437 := rfl
  have hBridge8 : (q11EdgeS004G024082E0LogY * q11EdgeS004G024082E0LogY) = N3.frac (43112220505024615263225) (5792003116132705562110969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G024082E0LogY ^ 2) = (q11EdgeS004G024082E0LogY * q11EdgeS004G024082E0LogY) := pow_two q11EdgeS004G024082E0LogY
  have hBridge10 : (q11EdgeS004G024082E0LogY ^ 2) = N3.frac (43112220505024615263225) (5792003116132705562110969) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5792003116132705562110969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5792003116132705562110969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (43112220505024615263225 : Int) * (5792003116132705562110969 : Int) = (43112220505024615263225 : Int) * 1 * 5792003116132705562110969 := rfl
  have hBridge15 : (q11EdgeS004G024082E0LogP0 * (q11EdgeS004G024082E0LogY ^ 2)) = N3.frac (43112220505024615263225) (5792003116132705562110969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5792003116132705562110969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5792003116132705562110969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (43112220505024615263225 : Int) * 5792003116132705562110969 = (43112220505024615263225 : Int) * 5792003116132705562110969 := rfl
  have hBridge19 : (q11EdgeS004G024082E0LogP0 * (q11EdgeS004G024082E0LogY ^ 2)) = q11EdgeS004G024082E0LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G024082E0LogY ^ 2) 0 q11EdgeS004G024082E0LogP0 q11EdgeS004G024082E0LogP1 q11EdgeS004G024082E0LogP0_exact hBridge19
theorem q11EdgeS004G024082E0LogP2_exact : (q11EdgeS004G024082E0LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G024082E0LogP2 := by
  have hBridge1 : q11EdgeS004G024082E0LogP2 = N3.frac (1858663556873864892336890240768433636037400625) (33547300097290971514532138737773996251031470118961) := rfl
  have hBridge2 : q11EdgeS004G024082E0LogP1 = N3.frac (43112220505024615263225) (5792003116132705562110969) := rfl
  have hBridge3 : q11EdgeS004G024082E0LogY = N3.frac (207634824885) (2406658080437) := rfl
  have hInt4 : (2406658080437 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2406658080437 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5792003116132705562110969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (207634824885 : Int) * (207634824885 : Int) * (5792003116132705562110969 : Int) = (43112220505024615263225 : Int) * 2406658080437 * 2406658080437 := rfl
  have hBridge8 : (q11EdgeS004G024082E0LogY * q11EdgeS004G024082E0LogY) = N3.frac (43112220505024615263225) (5792003116132705562110969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G024082E0LogY ^ 2) = (q11EdgeS004G024082E0LogY * q11EdgeS004G024082E0LogY) := pow_two q11EdgeS004G024082E0LogY
  have hBridge10 : (q11EdgeS004G024082E0LogY ^ 2) = N3.frac (43112220505024615263225) (5792003116132705562110969) := hBridge9.trans hBridge8
  have hInt11 : (5792003116132705562110969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5792003116132705562110969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (33547300097290971514532138737773996251031470118961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (43112220505024615263225 : Int) * (43112220505024615263225 : Int) * (33547300097290971514532138737773996251031470118961 : Int) = (1858663556873864892336890240768433636037400625 : Int) * 5792003116132705562110969 * 5792003116132705562110969 := rfl
  have hBridge15 : (q11EdgeS004G024082E0LogP1 * (q11EdgeS004G024082E0LogY ^ 2)) = N3.frac (1858663556873864892336890240768433636037400625) (33547300097290971514532138737773996251031470118961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (33547300097290971514532138737773996251031470118961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (33547300097290971514532138737773996251031470118961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1858663556873864892336890240768433636037400625 : Int) * 33547300097290971514532138737773996251031470118961 = (1858663556873864892336890240768433636037400625 : Int) * 33547300097290971514532138737773996251031470118961 := rfl
  have hBridge19 : (q11EdgeS004G024082E0LogP1 * (q11EdgeS004G024082E0LogY ^ 2)) = q11EdgeS004G024082E0LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G024082E0LogY ^ 2) 1 q11EdgeS004G024082E0LogP1 q11EdgeS004G024082E0LogP2 q11EdgeS004G024082E0LogP1_exact hBridge19
theorem q11EdgeS004G024082E0LogP3_exact : (q11EdgeS004G024082E0LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G024082E0LogP3 := by
  have hBridge1 : q11EdgeS004G024082E0LogP3 = N3.frac (80131113108599423202705261748439210398957778792246820087329154515625) (194306066701348323487553750248189553646000978848154069594279637568712983209) := rfl
  have hBridge2 : q11EdgeS004G024082E0LogP2 = N3.frac (1858663556873864892336890240768433636037400625) (33547300097290971514532138737773996251031470118961) := rfl
  have hBridge3 : q11EdgeS004G024082E0LogY = N3.frac (207634824885) (2406658080437) := rfl
  have hInt4 : (2406658080437 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2406658080437 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5792003116132705562110969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (207634824885 : Int) * (207634824885 : Int) * (5792003116132705562110969 : Int) = (43112220505024615263225 : Int) * 2406658080437 * 2406658080437 := rfl
  have hBridge8 : (q11EdgeS004G024082E0LogY * q11EdgeS004G024082E0LogY) = N3.frac (43112220505024615263225) (5792003116132705562110969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G024082E0LogY ^ 2) = (q11EdgeS004G024082E0LogY * q11EdgeS004G024082E0LogY) := pow_two q11EdgeS004G024082E0LogY
  have hBridge10 : (q11EdgeS004G024082E0LogY ^ 2) = N3.frac (43112220505024615263225) (5792003116132705562110969) := hBridge9.trans hBridge8
  have hInt11 : (33547300097290971514532138737773996251031470118961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5792003116132705562110969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (194306066701348323487553750248189553646000978848154069594279637568712983209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1858663556873864892336890240768433636037400625 : Int) * (43112220505024615263225 : Int) * (194306066701348323487553750248189553646000978848154069594279637568712983209 : Int) = (80131113108599423202705261748439210398957778792246820087329154515625 : Int) * 33547300097290971514532138737773996251031470118961 * 5792003116132705562110969 := rfl
  have hBridge15 : (q11EdgeS004G024082E0LogP2 * (q11EdgeS004G024082E0LogY ^ 2)) = N3.frac (80131113108599423202705261748439210398957778792246820087329154515625) (194306066701348323487553750248189553646000978848154069594279637568712983209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (194306066701348323487553750248189553646000978848154069594279637568712983209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (194306066701348323487553750248189553646000978848154069594279637568712983209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (80131113108599423202705261748439210398957778792246820087329154515625 : Int) * 194306066701348323487553750248189553646000978848154069594279637568712983209 = (80131113108599423202705261748439210398957778792246820087329154515625 : Int) * 194306066701348323487553750248189553646000978848154069594279637568712983209 := rfl
  have hBridge19 : (q11EdgeS004G024082E0LogP2 * (q11EdgeS004G024082E0LogY ^ 2)) = q11EdgeS004G024082E0LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G024082E0LogY ^ 2) 2 q11EdgeS004G024082E0LogP2 q11EdgeS004G024082E0LogP3 q11EdgeS004G024082E0LogP2_exact hBridge19
theorem q11EdgeS004G024082E0LogP4_exact : (q11EdgeS004G024082E0LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G024082E0LogP4 := by
  have hBridge1 : q11EdgeS004G024082E0LogP4 = N3.frac (3454630217651006793272522979835670840857987136373238994980630344058460292516243806750390625) (1125421343817698826844461173996955210617270816737971517467285997663233063093703666398809419491719521) := rfl
  have hBridge2 : q11EdgeS004G024082E0LogP3 = N3.frac (80131113108599423202705261748439210398957778792246820087329154515625) (194306066701348323487553750248189553646000978848154069594279637568712983209) := rfl
  have hBridge3 : q11EdgeS004G024082E0LogY = N3.frac (207634824885) (2406658080437) := rfl
  have hInt4 : (2406658080437 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2406658080437 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5792003116132705562110969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (207634824885 : Int) * (207634824885 : Int) * (5792003116132705562110969 : Int) = (43112220505024615263225 : Int) * 2406658080437 * 2406658080437 := rfl
  have hBridge8 : (q11EdgeS004G024082E0LogY * q11EdgeS004G024082E0LogY) = N3.frac (43112220505024615263225) (5792003116132705562110969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G024082E0LogY ^ 2) = (q11EdgeS004G024082E0LogY * q11EdgeS004G024082E0LogY) := pow_two q11EdgeS004G024082E0LogY
  have hBridge10 : (q11EdgeS004G024082E0LogY ^ 2) = N3.frac (43112220505024615263225) (5792003116132705562110969) := hBridge9.trans hBridge8
  have hInt11 : (194306066701348323487553750248189553646000978848154069594279637568712983209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5792003116132705562110969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1125421343817698826844461173996955210617270816737971517467285997663233063093703666398809419491719521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (80131113108599423202705261748439210398957778792246820087329154515625 : Int) * (43112220505024615263225 : Int) * (1125421343817698826844461173996955210617270816737971517467285997663233063093703666398809419491719521 : Int) = (3454630217651006793272522979835670840857987136373238994980630344058460292516243806750390625 : Int) * 194306066701348323487553750248189553646000978848154069594279637568712983209 * 5792003116132705562110969 := rfl
  have hBridge15 : (q11EdgeS004G024082E0LogP3 * (q11EdgeS004G024082E0LogY ^ 2)) = N3.frac (3454630217651006793272522979835670840857987136373238994980630344058460292516243806750390625) (1125421343817698826844461173996955210617270816737971517467285997663233063093703666398809419491719521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1125421343817698826844461173996955210617270816737971517467285997663233063093703666398809419491719521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1125421343817698826844461173996955210617270816737971517467285997663233063093703666398809419491719521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3454630217651006793272522979835670840857987136373238994980630344058460292516243806750390625 : Int) * 1125421343817698826844461173996955210617270816737971517467285997663233063093703666398809419491719521 = (3454630217651006793272522979835670840857987136373238994980630344058460292516243806750390625 : Int) * 1125421343817698826844461173996955210617270816737971517467285997663233063093703666398809419491719521 := rfl
  have hBridge19 : (q11EdgeS004G024082E0LogP3 * (q11EdgeS004G024082E0LogY ^ 2)) = q11EdgeS004G024082E0LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G024082E0LogY ^ 2) 3 q11EdgeS004G024082E0LogP3 q11EdgeS004G024082E0LogP4 q11EdgeS004G024082E0LogP3_exact hBridge19
theorem q11EdgeS004G024082E0LogP5_exact : (q11EdgeS004G024082E0LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G024082E0LogP5 := by
  have hBridge1 : q11EdgeS004G024082E0LogP5 = N3.frac (148936779706691384638970479837757776267976821218768761970875014846649639411442525605851945958776202522105947265625) (6518443930354368613075673396596623882206217593493257398098168368756699586329413526012051369875550324131179311852252425525849) := rfl
  have hBridge2 : q11EdgeS004G024082E0LogP4 = N3.frac (3454630217651006793272522979835670840857987136373238994980630344058460292516243806750390625) (1125421343817698826844461173996955210617270816737971517467285997663233063093703666398809419491719521) := rfl
  have hBridge3 : q11EdgeS004G024082E0LogY = N3.frac (207634824885) (2406658080437) := rfl
  have hInt4 : (2406658080437 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2406658080437 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5792003116132705562110969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (207634824885 : Int) * (207634824885 : Int) * (5792003116132705562110969 : Int) = (43112220505024615263225 : Int) * 2406658080437 * 2406658080437 := rfl
  have hBridge8 : (q11EdgeS004G024082E0LogY * q11EdgeS004G024082E0LogY) = N3.frac (43112220505024615263225) (5792003116132705562110969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G024082E0LogY ^ 2) = (q11EdgeS004G024082E0LogY * q11EdgeS004G024082E0LogY) := pow_two q11EdgeS004G024082E0LogY
  have hBridge10 : (q11EdgeS004G024082E0LogY ^ 2) = N3.frac (43112220505024615263225) (5792003116132705562110969) := hBridge9.trans hBridge8
  have hInt11 : (1125421343817698826844461173996955210617270816737971517467285997663233063093703666398809419491719521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5792003116132705562110969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (6518443930354368613075673396596623882206217593493257398098168368756699586329413526012051369875550324131179311852252425525849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3454630217651006793272522979835670840857987136373238994980630344058460292516243806750390625 : Int) * (43112220505024615263225 : Int) * (6518443930354368613075673396596623882206217593493257398098168368756699586329413526012051369875550324131179311852252425525849 : Int) = (148936779706691384638970479837757776267976821218768761970875014846649639411442525605851945958776202522105947265625 : Int) * 1125421343817698826844461173996955210617270816737971517467285997663233063093703666398809419491719521 * 5792003116132705562110969 := rfl
  have hBridge15 : (q11EdgeS004G024082E0LogP4 * (q11EdgeS004G024082E0LogY ^ 2)) = N3.frac (148936779706691384638970479837757776267976821218768761970875014846649639411442525605851945958776202522105947265625) (6518443930354368613075673396596623882206217593493257398098168368756699586329413526012051369875550324131179311852252425525849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (6518443930354368613075673396596623882206217593493257398098168368756699586329413526012051369875550324131179311852252425525849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (6518443930354368613075673396596623882206217593493257398098168368756699586329413526012051369875550324131179311852252425525849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (148936779706691384638970479837757776267976821218768761970875014846649639411442525605851945958776202522105947265625 : Int) * 6518443930354368613075673396596623882206217593493257398098168368756699586329413526012051369875550324131179311852252425525849 = (148936779706691384638970479837757776267976821218768761970875014846649639411442525605851945958776202522105947265625 : Int) * 6518443930354368613075673396596623882206217593493257398098168368756699586329413526012051369875550324131179311852252425525849 := rfl
  have hBridge19 : (q11EdgeS004G024082E0LogP4 * (q11EdgeS004G024082E0LogY ^ 2)) = q11EdgeS004G024082E0LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G024082E0LogY ^ 2) 4 q11EdgeS004G024082E0LogP4 q11EdgeS004G024082E0LogP5 q11EdgeS004G024082E0LogP4_exact hBridge19
theorem q11EdgeS004G024082E0LogP6_exact : (q11EdgeS004G024082E0LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G024082E0LogP6 := by
  have hBridge1 : q11EdgeS004G024082E0LogP6 = N3.frac (6420995288023154316575429189677797855197683649569148618286720786250228473058874647937061804402850131329722486711474353413906328369140625) (37754847556948823757013409207346811038066627516824696835997995692089069494651910850695923123366475594962836671289812036484914602697687536480315937681) := rfl
  have hBridge2 : q11EdgeS004G024082E0LogP5 = N3.frac (148936779706691384638970479837757776267976821218768761970875014846649639411442525605851945958776202522105947265625) (6518443930354368613075673396596623882206217593493257398098168368756699586329413526012051369875550324131179311852252425525849) := rfl
  have hBridge3 : q11EdgeS004G024082E0LogY = N3.frac (207634824885) (2406658080437) := rfl
  have hInt4 : (2406658080437 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2406658080437 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5792003116132705562110969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (207634824885 : Int) * (207634824885 : Int) * (5792003116132705562110969 : Int) = (43112220505024615263225 : Int) * 2406658080437 * 2406658080437 := rfl
  have hBridge8 : (q11EdgeS004G024082E0LogY * q11EdgeS004G024082E0LogY) = N3.frac (43112220505024615263225) (5792003116132705562110969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G024082E0LogY ^ 2) = (q11EdgeS004G024082E0LogY * q11EdgeS004G024082E0LogY) := pow_two q11EdgeS004G024082E0LogY
  have hBridge10 : (q11EdgeS004G024082E0LogY ^ 2) = N3.frac (43112220505024615263225) (5792003116132705562110969) := hBridge9.trans hBridge8
  have hInt11 : (6518443930354368613075673396596623882206217593493257398098168368756699586329413526012051369875550324131179311852252425525849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5792003116132705562110969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (37754847556948823757013409207346811038066627516824696835997995692089069494651910850695923123366475594962836671289812036484914602697687536480315937681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (148936779706691384638970479837757776267976821218768761970875014846649639411442525605851945958776202522105947265625 : Int) * (43112220505024615263225 : Int) * (37754847556948823757013409207346811038066627516824696835997995692089069494651910850695923123366475594962836671289812036484914602697687536480315937681 : Int) = (6420995288023154316575429189677797855197683649569148618286720786250228473058874647937061804402850131329722486711474353413906328369140625 : Int) * 6518443930354368613075673396596623882206217593493257398098168368756699586329413526012051369875550324131179311852252425525849 * 5792003116132705562110969 := rfl
  have hBridge15 : (q11EdgeS004G024082E0LogP5 * (q11EdgeS004G024082E0LogY ^ 2)) = N3.frac (6420995288023154316575429189677797855197683649569148618286720786250228473058874647937061804402850131329722486711474353413906328369140625) (37754847556948823757013409207346811038066627516824696835997995692089069494651910850695923123366475594962836671289812036484914602697687536480315937681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (37754847556948823757013409207346811038066627516824696835997995692089069494651910850695923123366475594962836671289812036484914602697687536480315937681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (37754847556948823757013409207346811038066627516824696835997995692089069494651910850695923123366475594962836671289812036484914602697687536480315937681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (6420995288023154316575429189677797855197683649569148618286720786250228473058874647937061804402850131329722486711474353413906328369140625 : Int) * 37754847556948823757013409207346811038066627516824696835997995692089069494651910850695923123366475594962836671289812036484914602697687536480315937681 = (6420995288023154316575429189677797855197683649569148618286720786250228473058874647937061804402850131329722486711474353413906328369140625 : Int) * 37754847556948823757013409207346811038066627516824696835997995692089069494651910850695923123366475594962836671289812036484914602697687536480315937681 := rfl
  have hBridge19 : (q11EdgeS004G024082E0LogP5 * (q11EdgeS004G024082E0LogY ^ 2)) = q11EdgeS004G024082E0LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G024082E0LogY ^ 2) 5 q11EdgeS004G024082E0LogP5 q11EdgeS004G024082E0LogP6 q11EdgeS004G024082E0LogP5_exact hBridge19
def q11EdgeS004G024082E0LogPositive : QI := ⟨((214305087829 : Rat) / 137438953472), ((857220351317 : Rat) / 549755813888)⟩
theorem q11EdgeS004G024082E0LogPositive_exact : logPos q11EdgeS004G024082E0LogArgument q11EdgeS004G024082E0LogK = q11EdgeS004G024082E0LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G024082E0LogArgument q11EdgeS004G024082E0LogK q11EdgeS004G024082E0LogDown q11EdgeS004G024082E0LogUp q11EdgeS004G024082E0LogY q11EdgeS004G024082E0LogH0 q11EdgeS004G024082E0LogP6 q11EdgeS004G024082E0LogPositive
    q11EdgeS004G024082E0LogDown_exact q11EdgeS004G024082E0LogUp_exact q11EdgeS004G024082E0LogY_exact q11EdgeS004G024082E0LogH0_exact q11EdgeS004G024082E0LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G024082E0LogDown = N3.frac (1307146452661) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G024082E0LogUp = N3.frac (653573226331) (549755813888) := rfl
  have hBridge6 : q11EdgeS004G024082E0LogY = N3.frac (207634824885) (2406658080437) := rfl
  have hBridge7 : q11EdgeS004G024082E0LogH0 = N3.frac (503171105687261441356174181404382021445566430417392328175713470889261076198978351523244558751626658880393498028043350518617148) (501920182637286383206826851537940038929878754698980819653558964394265868147364841502927955480417374958100807012623436765490373) := rfl
  have hBridge8 : q11EdgeS004G024082E0LogP6 = N3.frac (6420995288023154316575429189677797855197683649569148618286720786250228473058874647937061804402850131329722486711474353413906328369140625) (37754847556948823757013409207346811038066627516824696835997995692089069494651910850695923123366475594962836671289812036484914602697687536480315937681) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1307146452661 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1307146452660 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G024082E0LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (2406658080437 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2406658080436 rfl
  have hInt15 : (0 : Int) * 2406658080437 ≤ (207634824885 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 207634824885 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS004G024082E0LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2406658080437 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (501920182637286383206826851537940038929878754698980819653558964394265868147364841502927955480417374958100807012623436765490373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1207950263278440103231180302876127155368187055428997173187715100604497524685364410891339343451606273760245361508140908753552913209183133001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (207634824885 : Int) * (503171105687261441356174181404382021445566430417392328175713470889261076198978351523244558751626658880393498028043350518617148 : Int) * (1207950263278440103231180302876127155368187055428997173187715100604497524685364410891339343451606273760245361508140908753552913209183133001 : Int) = (104475844416566356951201923069457084394492500339349793519106718038027268783621511434434856963423095525528134122945373904121745457338127980 : Int) * 2406658080437 * 501920182637286383206826851537940038929878754698980819653558964394265868147364841502927955480417374958100807012623436765490373 := rfl
  have hBridge21 : (q11EdgeS004G024082E0LogY * q11EdgeS004G024082E0LogH0) = N3.frac (104475844416566356951201923069457084394492500339349793519106718038027268783621511434434856963423095525528134122945373904121745457338127980) (1207950263278440103231180302876127155368187055428997173187715100604497524685364410891339343451606273760245361508140908753552913209183133001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1207950263278440103231180302876127155368187055428997173187715100604497524685364410891339343451606273760245361508140908753552913209183133001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1207950263278440103231180302876127155368187055428997173187715100604497524685364410891339343451606273760245361508140908753552913209183133001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (104475844416566356951201923069457084394492500339349793519106718038027268783621511434434856963423095525528134122945373904121745457338127980 : Int) * (1207950263278440103231180302876127155368187055428997173187715100604497524685364410891339343451606273760245361508140908753552913209183133001 : Int) = (208951688833132713902403846138914168788985000678699587038213436076054537567243022868869713926846191051056268245890747808243490914676255960 : Int) * 1 * 1207950263278440103231180302876127155368187055428997173187715100604497524685364410891339343451606273760245361508140908753552913209183133001 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS004G024082E0LogY * q11EdgeS004G024082E0LogH0)) = N3.frac (208951688833132713902403846138914168788985000678699587038213436076054537567243022868869713926846191051056268245890747808243490914676255960) (1207950263278440103231180302876127155368187055428997173187715100604497524685364410891339343451606273760245361508140908753552913209183133001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2406658080437 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (37754847556948823757013409207346811038066627516824696835997995692089069494651910850695923123366475594962836671289812036484914602697687536480315937681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (90863008948598015223698913919022457970606793115351608808757403713502475296428461405429902049662883696651268009678689784641322386636287188364536565814653177246597 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (207634824885 : Int) * (6420995288023154316575429189677797855197683649569148618286720786250228473058874647937061804402850131329722486711474353413906328369140625 : Int) * (90863008948598015223698913919022457970606793115351608808757403713502475296428461405429902049662883696651268009678689784641322386636287188364536565814653177246597 : Int) = (1333222232216097784347471092692467007236399631635917879056502979173955704794820377819577854258607909013546180723983716891265042414719821309814453125 : Int) * 2406658080437 * 37754847556948823757013409207346811038066627516824696835997995692089069494651910850695923123366475594962836671289812036484914602697687536480315937681 := rfl
  have hBridge31 : (q11EdgeS004G024082E0LogY * q11EdgeS004G024082E0LogP6) = N3.frac (1333222232216097784347471092692467007236399631635917879056502979173955704794820377819577854258607909013546180723983716891265042414719821309814453125) (90863008948598015223698913919022457970606793115351608808757403713502475296428461405429902049662883696651268009678689784641322386636287188364536565814653177246597) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2406658080437 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2406658080437 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (5792003116132705562110969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (207634824885 : Int) * (207634824885 : Int) * (5792003116132705562110969 : Int) = (43112220505024615263225 : Int) * 2406658080437 * 2406658080437 := rfl
  have hBridge36 : (q11EdgeS004G024082E0LogY * q11EdgeS004G024082E0LogY) = N3.frac (43112220505024615263225) (5792003116132705562110969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS004G024082E0LogY ^ 2) = (q11EdgeS004G024082E0LogY * q11EdgeS004G024082E0LogY) := pow_two q11EdgeS004G024082E0LogY
  have hBridge38 : (q11EdgeS004G024082E0LogY ^ 2) = N3.frac (43112220505024615263225) (5792003116132705562110969) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (5792003116132705562110969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (5792003116132705562110969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 5792003116132705562110969 - (43112220505024615263225 : Int) * 1) * (5792003116132705562110969 : Int) = (5748890895627680946847744 : Int) * 1 * 5792003116132705562110969 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS004G024082E0LogY ^ 2)) = N3.frac (5748890895627680946847744) (5792003116132705562110969) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (90863008948598015223698913919022457970606793115351608808757403713502475296428461405429902049662883696651268009678689784641322386636287188364536565814653177246597 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5792003116132705562110969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (90186678843279019795690720216897565616076476155738108264632067744605135652292100388653073003559679607747307574656351082551603346793315891838842228050873309724672 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (5748890895627680946847744 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (1333222232216097784347471092692467007236399631635917879056502979173955704794820377819577854258607909013546180723983716891265042414719821309814453125 : Int) * 5792003116132705562110969 * (90186678843279019795690720216897565616076476155738108264632067744605135652292100388653073003559679607747307574656351082551603346793315891838842228050873309724672 : Int) = (1333222232216097784347471092692467007236399631635917879056502979173955704794820377819577854258607909013546180723983716891265042414719821309814453125 : Int) * 90863008948598015223698913919022457970606793115351608808757403713502475296428461405429902049662883696651268009678689784641322386636287188364536565814653177246597 * (5748890895627680946847744 : Int) := rfl
  have hBridge49 : ((q11EdgeS004G024082E0LogY * q11EdgeS004G024082E0LogP6) / ((1 : Rat) - (q11EdgeS004G024082E0LogY ^ 2))) = N3.frac (1333222232216097784347471092692467007236399631635917879056502979173955704794820377819577854258607909013546180723983716891265042414719821309814453125) (90186678843279019795690720216897565616076476155738108264632067744605135652292100388653073003559679607747307574656351082551603346793315891838842228050873309724672) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (90186678843279019795690720216897565616076476155738108264632067744605135652292100388653073003559679607747307574656351082551603346793315891838842228050873309724672 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (45093339421639509897845360108448782808038238077869054132316033872302567826146050194326536501779839803873653787328175541275801673396657945919421114025436654862336 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (1333222232216097784347471092692467007236399631635917879056502979173955704794820377819577854258607909013546180723983716891265042414719821309814453125 : Int) * (45093339421639509897845360108448782808038238077869054132316033872302567826146050194326536501779839803873653787328175541275801673396657945919421114025436654862336 : Int) = (1333222232216097784347471092692467007236399631635917879056502979173955704794820377819577854258607909013546180723983716891265042414719821309814453125 : Int) * 1 * 90186678843279019795690720216897565616076476155738108264632067744605135652292100388653073003559679607747307574656351082551603346793315891838842228050873309724672 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS004G024082E0LogY * q11EdgeS004G024082E0LogP6) / ((1 : Rat) - (q11EdgeS004G024082E0LogY ^ 2)))) = N3.frac (1333222232216097784347471092692467007236399631635917879056502979173955704794820377819577854258607909013546180723983716891265042414719821309814453125) (45093339421639509897845360108448782808038238077869054132316033872302567826146050194326536501779839803873653787328175541275801673396657945919421114025436654862336) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge60 : (q11EdgeS004G024082E0LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS004G024082E0LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS004G024082E0LogK : Rat) = N3.frac (2) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS004G024082E0LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((653573226331 : Int) * 1099511627776 - (1307146452661 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge70 : (q11EdgeS004G024082E0LogUp - q11EdgeS004G024082E0LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1307146452661 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1307146452661 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 1099511627776 * (1307146452661 : Int) = (1 : Int) * 1099511627776 * (1307146452661 : Int) := rfl
  have hBridge76 : ((q11EdgeS004G024082E0LogUp - q11EdgeS004G024082E0LogDown) / q11EdgeS004G024082E0LogDown) = N3.frac (1) (1307146452661) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (1207950263278440103231180302876127155368187055428997173187715100604497524685364410891339343451606273760245361508140908753552913209183133001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (45093339421639509897845360108448782808038238077869054132316033872302567826146050194326536501779839803873653787328175541275801673396657945919421114025436654862336 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (70860961948290658410899851598990944412631516979508513636496624656475463726800936019655985931368319691801455951515704422004831201051891057873376036325686171926528 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((208951688833132713902403846138914168788985000678699587038213436076054537567243022868869713926846191051056268245890747808243490914676255960 : Int) * 45093339421639509897845360108448782808038238077869054132316033872302567826146050194326536501779839803873653787328175541275801673396657945919421114025436654862336 - (1333222232216097784347471092692467007236399631635917879056502979173955704794820377819577854258607909013546180723983716891265042414719821309814453125 : Int) * 1207950263278440103231180302876127155368187055428997173187715100604497524685364410891339343451606273760245361508140908753552913209183133001) * (70860961948290658410899851598990944412631516979508513636496624656475463726800936019655985931368319691801455951515704422004831201051891057873376036325686171926528 : Int) = (12257555730189995009679837031899576702267407610139713301353463343145289872502221698828998898966869326291748099919539645570590077905779612553261070757148312926255 : Int) * 1207950263278440103231180302876127155368187055428997173187715100604497524685364410891339343451606273760245361508140908753552913209183133001 * 45093339421639509897845360108448782808038238077869054132316033872302567826146050194326536501779839803873653787328175541275801673396657945919421114025436654862336 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS004G024082E0LogY * q11EdgeS004G024082E0LogH0)) - ((2 : Rat) * ((q11EdgeS004G024082E0LogY * q11EdgeS004G024082E0LogP6) / ((1 : Rat) - (q11EdgeS004G024082E0LogY ^ 2))))) = N3.frac (12257555730189995009679837031899576702267407610139713301353463343145289872502221698828998898966869326291748099919539645570590077905779612553261070757148312926255) (70860961948290658410899851598990944412631516979508513636496624656475463726800936019655985931368319691801455951515704422004831201051891057873376036325686171926528) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS004G024082E0LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (70860961948290658410899851598990944412631516979508513636496624656475463726800936019655985931368319691801455951515704422004831201051891057873376036325686171926528 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (33789139722962693410348821448798629957500227441553360765693962410199863303566425332859032598194274755383232093580105029108443832899041680275619524157374464000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((12257555730189995009679837031899576702267407610139713301353463343145289872502221698828998898966869326291748099919539645570590077905779612553261070757148312926255 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 70860961948290658410899851598990944412631516979508513636496624656475463726800936019655985931368319691801455951515704422004831201051891057873376036325686171926528) * (33789139722962693410348821448798629957500227441553360765693962410199863303566425332859032598194274755383232093580105029108443832899041680275619524157374464000000000000000000000 : Int) = (52686551905935512987537677566862891431124079468393614542105575607777545656987891141864376776716757235615496691383588218225508685161811329889902883826431357160353589740064601851 : Int) * 70860961948290658410899851598990944412631516979508513636496624656475463726800936019655985931368319691801455951515704422004831201051891057873376036325686171926528 * 500000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS004G024082E0LogY * q11EdgeS004G024082E0LogH0)) - ((2 : Rat) * ((q11EdgeS004G024082E0LogY * q11EdgeS004G024082E0LogP6) / ((1 : Rat) - (q11EdgeS004G024082E0LogY ^ 2))))) + ((q11EdgeS004G024082E0LogK : Rat) * L2.lo)) = N3.frac (52686551905935512987537677566862891431124079468393614542105575607777545656987891141864376776716757235615496691383588218225508685161811329889902883826431357160353589740064601851) (33789139722962693410348821448798629957500227441553360765693962410199863303566425332859032598194274755383232093580105029108443832899041680275619524157374464000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (1207950263278440103231180302876127155368187055428997173187715100604497524685364410891339343451606273760245361508140908753552913209183133001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (45093339421639509897845360108448782808038238077869054132316033872302567826146050194326536501779839803873653787328175541275801673396657945919421114025436654862336 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (496026733638034608876298961192936610888420618856559595455476372595328246087606552137591901519578237842610191660609930954033818407363237405113632254279803203485696 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((208951688833132713902403846138914168788985000678699587038213436076054537567243022868869713926846191051056268245890747808243490914676255960 : Int) * 45093339421639509897845360108448782808038238077869054132316033872302567826146050194326536501779839803873653787328175541275801673396657945919421114025436654862336 + (1333222232216097784347471092692467007236399631635917879056502979173955704794820377819577854258607909013546180723983716891265042414719821309814453125 : Int) * 1207950263278440103231180302876127155368187055428997173187715100604497524685364410891339343451606273760245361508140908753552913209183133001) * (496026733638034608876298961192936610888420618856559595455476372595328246087606552137591901519578237842610191660609930954033818407363237405113632254279803203485696 : Int) = (85802890111359295956867613374552681279911087545137193901370233595356272173057378917308478341080115996835926073435075534970058187112065118805951331368854108452535 : Int) * 1207950263278440103231180302876127155368187055428997173187715100604497524685364410891339343451606273760245361508140908753552913209183133001 * 45093339421639509897845360108448782808038238077869054132316033872302567826146050194326536501779839803873653787328175541275801673396657945919421114025436654862336 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS004G024082E0LogY * q11EdgeS004G024082E0LogH0)) + ((2 : Rat) * ((q11EdgeS004G024082E0LogY * q11EdgeS004G024082E0LogP6) / ((1 : Rat) - (q11EdgeS004G024082E0LogY ^ 2))))) = N3.frac (85802890111359295956867613374552681279911087545137193901370233595356272173057378917308478341080115996835926073435075534970058187112065118805951331368854108452535) (496026733638034608876298961192936610888420618856559595455476372595328246087606552137591901519578237842610191660609930954033818407363237405113632254279803203485696) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (496026733638034608876298961192936610888420618856559595455476372595328246087606552137591901519578237842610191660609930954033818407363237405113632254279803203485696 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1307146452661 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (496026733638034608876298961192936610888420618856559595455476372595328246087606552137591901519578237842610191660609930954033818407363237405113632254279803203485696 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((85802890111359295956867613374552681279911087545137193901370233595356272173057378917308478341080115996835926073435075534970058187112065118805951331368854108452535 : Int) * 1307146452661 + (1 : Int) * 496026733638034608876298961192936610888420618856559595455476372595328246087606552137591901519578237842610191660609930954033818407363237405113632254279803203485696) * (496026733638034608876298961192936610888420618856559595455476372595328246087606552137591901519578237842610191660609930954033818407363237405113632254279803203485696 : Int) = (85802890111738768916938963499189776289069110191734231560204744743894251376792175110152297702698080518144287999247641607481192354214692219041944416670914969548471 : Int) * 496026733638034608876298961192936610888420618856559595455476372595328246087606552137591901519578237842610191660609930954033818407363237405113632254279803203485696 * 1307146452661 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS004G024082E0LogY * q11EdgeS004G024082E0LogH0)) + ((2 : Rat) * ((q11EdgeS004G024082E0LogY * q11EdgeS004G024082E0LogP6) / ((1 : Rat) - (q11EdgeS004G024082E0LogY ^ 2))))) + ((q11EdgeS004G024082E0LogUp - q11EdgeS004G024082E0LogDown) / q11EdgeS004G024082E0LogDown)) = N3.frac (85802890111738768916938963499189776289069110191734231560204744743894251376792175110152297702698080518144287999247641607481192354214692219041944416670914969548471) (496026733638034608876298961192936610888420618856559595455476372595328246087606552137591901519578237842610191660609930954033818407363237405113632254279803203485696) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS004G024082E0LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (496026733638034608876298961192936610888420618856559595455476372595328246087606552137591901519578237842610191660609930954033818407363237405113632254279803203485696 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (236523978060738853872441750141590409702501592090873525359857736871399043124964977330013228187359923287682624655060735203759106830293291761929336669101621248000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((85802890111738768916938963499189776289069110191734231560204744743894251376792175110152297702698080518144287999247641607481192354214692219041944416670914969548471 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 496026733638034608876298961192936610888420618856559595455476372595328246087606552137591901519578237842610191660609930954033818407363237405113632254279803203485696) * (236523978060738853872441750141590409702501592090873525359857736871399043124964977330013228187359923287682624655060735203759106830293291761929336669101621248000000000000000000000 : Int) = (368805863341743523778942330759086768162204233827708411379789298657705120786519939971514745857439477171743300401758834913906438886130664573567424700995531305597191917668557799203 : Int) * 496026733638034608876298961192936610888420618856559595455476372595328246087606552137591901519578237842610191660609930954033818407363237405113632254279803203485696 * 250000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS004G024082E0LogY * q11EdgeS004G024082E0LogH0)) + ((2 : Rat) * ((q11EdgeS004G024082E0LogY * q11EdgeS004G024082E0LogP6) / ((1 : Rat) - (q11EdgeS004G024082E0LogY ^ 2))))) + ((q11EdgeS004G024082E0LogUp - q11EdgeS004G024082E0LogDown) / q11EdgeS004G024082E0LogDown)) + ((q11EdgeS004G024082E0LogK : Rat) * L2.hi)) = N3.frac (368805863341743523778942330759086768162204233827708411379789298657705120786519939971514745857439477171743300401758834913906438886130664573567424700995531305597191917668557799203) (236523978060738853872441750141590409702501592090873525359857736871399043124964977330013228187359923287682624655060735203759106830293291761929336669101621248000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (33789139722962693410348821448798629957500227441553360765693962410199863303566425332859032598194274755383232093580105029108443832899041680275619524157374464000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (1714440702632 : Int) * 33789139722962693410348821448798629957500227441553360765693962410199863303566425332859032598194274755383232093580105029108443832899041680275619524157374464000000000000000000000 ≤ (52686551905935512987537677566862891431124079468393614542105575607777545656987891141864376776716757235615496691383588218225508685161811329889902883826431357160353589740064601851 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 32889205851510918780621478629544572526492324417467891329679905300140579361387924139628898968932373445303752951787307268348457428659410247089591160014819258823323104590352613376 rfl
  have hInt114 : (52686551905935512987537677566862891431124079468393614542105575607777545656987891141864376776716757235615496691383588218225508685161811329889902883826431357160353589740064601851 : Int) * 1099511627776 < ((1714440702632 : Int)+1) * 33789139722962693410348821448798629957500227441553360765693962410199863303566425332859032598194274755383232093580105029108443832899041680275619524157374464000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 899933871451774629727342819254057431007903024085469436014057110059283942178501193230133629261901310079479141792797760759986404239631433186028364142555205176676895409647386623 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS004G024082E0LogY * q11EdgeS004G024082E0LogH0)) - ((2 : Rat) * ((q11EdgeS004G024082E0LogY * q11EdgeS004G024082E0LogP6) / ((1 : Rat) - (q11EdgeS004G024082E0LogY ^ 2))))) + ((q11EdgeS004G024082E0LogK : Rat) * L2.lo))) = N3.frac (1714440702632) 1099511627776 := root129_rdn_cert (1714440702632 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (236523978060738853872441750141590409702501592090873525359857736871399043124964977330013228187359923287682624655060735203759106830293291761929336669101621248000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((1714440702634 : Int)-1) * 236523978060738853872441750141590409702501592090873525359857736871399043124964977330013228187359923287682624655060735203759106830293291761929336669101621248000000000000000000000 < (368805863341743523778942330759086768162204233827708411379789298657705120786519939971514745857439477171743300401758834913906438886130664573567424700995531305597191917668557799203 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 208031415898897816442396918797139093984236123386931340316162543708408839177190037378324533906290528432475227556207901656450697723173517609711360218572639186426960656030685462527 rfl
  have hInt118 : (368805863341743523778942330759086768162204233827708411379789298657705120786519939971514745857439477171743300401758834913906438886130664573567424700995531305597191917668557799203 : Int) * 1099511627776 ≤ (1714440702634 : Int) * 236523978060738853872441750141590409702501592090873525359857736871399043124964977330013228187359923287682624655060735203759106830293291761929336669101621248000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 28492562161841037430044831344451315718265468703942185043695193162990203947774939951688694281069394855207397098852833547308409107119774152217976450528982061573039343969314537472 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS004G024082E0LogY * q11EdgeS004G024082E0LogH0)) + ((2 : Rat) * ((q11EdgeS004G024082E0LogY * q11EdgeS004G024082E0LogP6) / ((1 : Rat) - (q11EdgeS004G024082E0LogY ^ 2))))) + ((q11EdgeS004G024082E0LogUp - q11EdgeS004G024082E0LogDown) / q11EdgeS004G024082E0LogDown)) + ((q11EdgeS004G024082E0LogK : Rat) * L2.hi))) = N3.frac (1714440702634) 1099511627776 := root129_rup_cert (1714440702634 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS004G024082E0LogPositive.lo = N3.frac (214305087829) (137438953472) := rfl
  have hBridge121 : q11EdgeS004G024082E0LogPositive.hi = N3.frac (857220351317) (549755813888) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1714440702632 : Int) * 137438953472 = (214305087829 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS004G024082E0LogY * q11EdgeS004G024082E0LogH0)) - ((2 : Rat) * ((q11EdgeS004G024082E0LogY * q11EdgeS004G024082E0LogP6) / ((1 : Rat) - (q11EdgeS004G024082E0LogY ^ 2))))) + ((q11EdgeS004G024082E0LogK : Rat) * L2.lo))) = q11EdgeS004G024082E0LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1714440702634 : Int) * 549755813888 = (857220351317 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS004G024082E0LogY * q11EdgeS004G024082E0LogH0)) + ((2 : Rat) * ((q11EdgeS004G024082E0LogY * q11EdgeS004G024082E0LogP6) / ((1 : Rat) - (q11EdgeS004G024082E0LogY ^ 2))))) + ((q11EdgeS004G024082E0LogUp - q11EdgeS004G024082E0LogDown) / q11EdgeS004G024082E0LogDown)) + ((q11EdgeS004G024082E0LogK : Rat) * L2.hi))) = q11EdgeS004G024082E0LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS004G024082E0LogValue : QI := ⟨((214305087829 : Rat) / 137438953472), ((857220351317 : Rat) / 549755813888)⟩
theorem q11EdgeS004G024082E0LogValue_exact : logI q11EdgeS004G024082E0LogArgument = q11EdgeS004G024082E0LogValue := by
  refine q11LogI082_exact q11EdgeS004G024082E0LogArgument q11EdgeS004G024082E0LogK q11EdgeS004G024082E0LogPositive q11EdgeS004G024082E0LogValue q11EdgeS004G024082E0LogK_exact q11EdgeS004G024082E0LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G024082E0LogArgument = N3.frac (164860494203286250586637456922212053895931601) (34668271096992912541193318904224190025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (34668271096992912541193318904224190025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 34668271096992912541193318904224190024999999 rfl
  have hInt7 : (0 : Int) * 34668271096992912541193318904224190025000000 < (164860494203286250586637456922212053895931601 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 164860494203286250586637456922212053895931600 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G024082E0LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G024082E0LogPositive.lo = N3.frac (214305087829) (137438953472) := rfl
  have hBridge10 : q11EdgeS004G024082E0LogPositive.hi = N3.frac (857220351317) (549755813888) := rfl
  have hBridge11 : q11EdgeS004G024082E0LogValue.lo = N3.frac (214305087829) (137438953472) := rfl
  have hBridge12 : q11EdgeS004G024082E0LogValue.hi = N3.frac (857220351317) (549755813888) := rfl
  have hInt13 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (214305087829 : Int) * 137438953472 = (214305087829 : Int) * 137438953472 := rfl
  have hBridge16 : q11EdgeS004G024082E0LogPositive.lo = q11EdgeS004G024082E0LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (857220351317 : Int) * 549755813888 = (857220351317 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS004G024082E0LogPositive.hi = q11EdgeS004G024082E0LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G024082E0AtanMagnitude : Rat := ((11898625880817962885449 : Rat) / 4825266453950000000000)
def q11EdgeS004G024082E0AtanReduced : Rat := ((4825266453950000000000 : Rat) / 11898625880817962885449)
def q11EdgeS004G024082E0AtanRatio : Rat := ((-2248092972917962885449 : Rat) / 28622518215585925770898)
def q11EdgeS004G024082E0AtanDown : Rat := ((-21589682863 : Rat) / 274877906944)
def q11EdgeS004G024082E0AtanUp : Rat := ((-86358731451 : Rat) / 1099511627776)
def q11EdgeS004G024082E0AtanIndex : Nat := 2
theorem q11EdgeS004G024082E0AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G024082E0AtanArgument = q11EdgeS004G024082E0AtanMagnitude := by
  have hBridge1 : q11EdgeS004G024082E0AtanArgument = N3.frac (11898625880817962885449) (4825266453950000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (4825266453950000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4825266453949999999999 rfl
  have hInt5 : (0 : Int) * 4825266453950000000000 ≤ (11898625880817962885449 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 11898625880817962885449 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS004G024082E0AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G024082E0AtanMagnitude = N3.frac (11898625880817962885449) (4825266453950000000000) := rfl
  have hInt8 : (4825266453950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4825266453950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (11898625880817962885449 : Int) * 4825266453950000000000 = (11898625880817962885449 : Int) * 4825266453950000000000 := rfl
  have hBridge11 : q11EdgeS004G024082E0AtanArgument = q11EdgeS004G024082E0AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G024082E0AtanReduced_exact : q11AtanPArg082 q11EdgeS004G024082E0AtanMagnitude = q11EdgeS004G024082E0AtanReduced := by
  have hBridge1 : q11EdgeS004G024082E0AtanMagnitude = N3.frac (11898625880817962885449) (4825266453950000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (4825266453950000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4825266453949999999999 rfl
  have hInt5 : (1 : Int) * 4825266453950000000000 < (11898625880817962885449 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7073359426867962885448 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS004G024082E0AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4825266453950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (11898625880817962885449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (11898625880817962885449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 4825266453950000000000 * (11898625880817962885449 : Int) = (4825266453950000000000 : Int) * 1 * (11898625880817962885449 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS004G024082E0AtanMagnitude) = N3.frac (4825266453950000000000) (11898625880817962885449) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS004G024082E0AtanReduced = N3.frac (4825266453950000000000) (11898625880817962885449) := rfl
  have hInt14 : (11898625880817962885449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11898625880817962885449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (4825266453950000000000 : Int) * 11898625880817962885449 = (4825266453950000000000 : Int) * 11898625880817962885449 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS004G024082E0AtanMagnitude) = q11EdgeS004G024082E0AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS004G024082E0AtanIndex_exact : atIdx q11EdgeS004G024082E0AtanReduced = q11EdgeS004G024082E0AtanIndex := by
  have hBridge1 : q11EdgeS004G024082E0AtanReduced = N3.frac (4825266453950000000000) (11898625880817962885449) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (11898625880817962885449 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11898625880817962885448 rfl
  have hInt12 : (1 : Int) * 11898625880817962885449 ≤ (4825266453950000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 26703505750782037114551 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS004G024082E0AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt23 : 0 < (11898625880817962885449 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11898625880817962885448 rfl
  have hInt24 : (3 : Int) * 11898625880817962885449 ≤ (4825266453950000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2906253989146111343653 rfl
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS004G024082E0AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := rfl
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (11898625880817962885449 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11898625880817962885448 rfl
  have hInt35 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt36 : (4825266453950000000000 : Int) * 8 < (5 : Int) * 11898625880817962885449 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 20890997772489814427244 rfl
  have hBridge37 : q11EdgeS004G024082E0AtanReduced < ((5 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge33] using N3.lt hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_pos hBridge37, q11EdgeS004G024082E0AtanIndex]
theorem q11EdgeS004G024082E0AtanRatio_exact : (q11EdgeS004G024082E0AtanReduced - (q11EdgeS004G024082E0AtanIndex : Rat) / 4) / (1 + q11EdgeS004G024082E0AtanReduced * ((q11EdgeS004G024082E0AtanIndex : Rat) / 4)) = q11EdgeS004G024082E0AtanRatio := by
  have hBridge1 : q11EdgeS004G024082E0AtanReduced = N3.frac (4825266453950000000000) (11898625880817962885449) := rfl
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge3 : (q11EdgeS004G024082E0AtanIndex : Rat) = (2 : Rat) := by simp only [q11EdgeS004G024082E0AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS004G024082E0AtanIndex : Rat) = N3.frac (2) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2 : Int) * 1 * (2 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G024082E0AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (2) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (11898625880817962885449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (23797251761635925770898 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((4825266453950000000000 : Int) * 2 - (1 : Int) * 11898625880817962885449) * (23797251761635925770898 : Int) = (-2248092972917962885449 : Int) * 11898625880817962885449 * 2 := rfl
  have hBridge16 : (q11EdgeS004G024082E0AtanReduced - ((q11EdgeS004G024082E0AtanIndex : Rat) / (4 : Rat))) = N3.frac (-2248092972917962885449) (23797251761635925770898) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (11898625880817962885449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11898625880817962885449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4825266453950000000000 : Int) * (1 : Int) * (11898625880817962885449 : Int) = (2412633226975000000000 : Int) * 11898625880817962885449 * 2 := rfl
  have hBridge22 : (q11EdgeS004G024082E0AtanReduced * ((q11EdgeS004G024082E0AtanIndex : Rat) / (4 : Rat))) = N3.frac (2412633226975000000000) (11898625880817962885449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (11898625880817962885449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (11898625880817962885449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 11898625880817962885449 + (2412633226975000000000 : Int) * 1) * (11898625880817962885449 : Int) = (14311259107792962885449 : Int) * 1 * 11898625880817962885449 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G024082E0AtanReduced * ((q11EdgeS004G024082E0AtanIndex : Rat) / (4 : Rat)))) = N3.frac (14311259107792962885449) (11898625880817962885449) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (23797251761635925770898 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (11898625880817962885449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (28622518215585925770898 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (14311259107792962885449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-2248092972917962885449 : Int) * 11898625880817962885449 * (28622518215585925770898 : Int) = (-2248092972917962885449 : Int) * 23797251761635925770898 * (14311259107792962885449 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G024082E0AtanReduced - ((q11EdgeS004G024082E0AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G024082E0AtanReduced * ((q11EdgeS004G024082E0AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-2248092972917962885449) (28622518215585925770898) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G024082E0AtanRatio = N3.frac (-2248092972917962885449) (28622518215585925770898) := rfl
  have hInt35 : (28622518215585925770898 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (28622518215585925770898 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-2248092972917962885449 : Int) * 28622518215585925770898 = (-2248092972917962885449 : Int) * 28622518215585925770898 := rfl
  have hBridge38 : ((q11EdgeS004G024082E0AtanReduced - ((q11EdgeS004G024082E0AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G024082E0AtanReduced * ((q11EdgeS004G024082E0AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G024082E0AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G024082E0AtanDown_exact : rdn q11EdgeS004G024082E0AtanRatio = q11EdgeS004G024082E0AtanDown := by
  have hBridge1 : q11EdgeS004G024082E0AtanRatio = N3.frac (-2248092972917962885449) (28622518215585925770898) := rfl
  have hInt2 : 0 < (28622518215585925770898 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-86358731452 : Int) * 28622518215585925770898 ≤ (-2248092972917962885449 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 14946747789802644252472 rfl
  have hInt4 : (-2248092972917962885449 : Int) * 1099511627776 < ((-86358731452 : Int)+1) * 28622518215585925770898 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 13675770425783281518425 rfl
  have hBridge5 : (rdn q11EdgeS004G024082E0AtanRatio) = N3.frac (-86358731452) 1099511627776 := root129_rdn_cert (-86358731452 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G024082E0AtanDown = N3.frac (-21589682863) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-86358731452 : Int) * 274877906944 = (-21589682863 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G024082E0AtanRatio) = q11EdgeS004G024082E0AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G024082E0AtanUp_exact : rup q11EdgeS004G024082E0AtanRatio = q11EdgeS004G024082E0AtanUp := by
  have hBridge1 : q11EdgeS004G024082E0AtanRatio = N3.frac (-2248092972917962885449) (28622518215585925770898) := rfl
  have hInt2 : 0 < (28622518215585925770898 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-86358731451 : Int)-1) * 28622518215585925770898 < (-2248092972917962885449 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 14946747789802644252471 rfl
  have hInt4 : (-2248092972917962885449 : Int) * 1099511627776 ≤ (-86358731451 : Int) * 28622518215585925770898 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 13675770425783281518426 rfl
  have hBridge5 : (rup q11EdgeS004G024082E0AtanRatio) = N3.frac (-86358731451) 1099511627776 := root129_rup_cert (-86358731451 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G024082E0AtanUp = N3.frac (-86358731451) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-86358731451 : Int) * 1099511627776 = (-86358731451 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G024082E0AtanRatio) = q11EdgeS004G024082E0AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G024082E0AtanH0 : Rat := ((1216502145727534399906667715234240392241220423554723796755834110895345892058293182755729963504513473216808586060310579 : Rat) / (495 * 2 ^ 380))
def q11EdgeS004G024082E0AtanH1 : Rat := ((5357957060761831118515932594225234444546775622283213332236706564008465670794297712594601378989 : Rat) / (495 * 2 ^ 304))
def q11EdgeS004G024082E0AtanH2 : Rat := ((42517280094323164755282191450849485995089277034550195759242524416408179 : Rat) / (495 * 2 ^ 228))
def q11EdgeS004G024082E0AtanH3 : Rat := ((562491940981897000787515585122740437136123290879 : Rat) / (693 * 2 ^ 152))
def q11EdgeS004G024082E0AtanH4 : Rat := ((826941471329933314719575 : Rat) / (99 * 2 ^ 76))
def q11EdgeS004G024082E0AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G024082E0AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G024082E0AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G024082E0AtanP1 : Rat := ((466114406124915876769 : Rat) / (1 * 2 ^ 76))
def q11EdgeS004G024082E0AtanP2 : Rat := ((217262639597183015415907244696967993879361 : Rat) / (1 * 2 ^ 152))
def q11EdgeS004G024082E0AtanP3 : Rat := ((101269246228972593618303821666257183128990770845937404928464609 : Rat) / (1 * 2 ^ 228))
def q11EdgeS004G024082E0AtanP4 : Rat := ((47203054564735437147102935025399753167466689065538307973742188474388992358221768321 : Rat) / (1 * 2 ^ 304))
def q11EdgeS004G024082E0AtanP5 : Rat := ((22002023745723657780101093979975656017191403750200369842649126821376620689234226239202245441559304034849 : Rat) / (1 * 2 ^ 380))
def q11EdgeS004G024082E0AtanP6 : Rat := ((10255460231784279873208528266413565154878223747994232506532865073087213901374256583309406997731876722422958948716602165522881 : Rat) / (1 * 2 ^ 456))
theorem q11EdgeS004G024082E0AtanH6_exact : hsum (-q11EdgeS004G024082E0AtanDown ^ 2) 6 0 = q11EdgeS004G024082E0AtanH6 := by
  have hBridge1 : q11EdgeS004G024082E0AtanDown = N3.frac (-21589682863) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-21589682863 : Int) * (-21589682863 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (466114406124915876769 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS004G024082E0AtanDown * q11EdgeS004G024082E0AtanDown) = N3.frac (466114406124915876769) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G024082E0AtanDown ^ 2) = (q11EdgeS004G024082E0AtanDown * q11EdgeS004G024082E0AtanDown) := pow_two q11EdgeS004G024082E0AtanDown
  have hBridge8 : (q11EdgeS004G024082E0AtanDown ^ 2) = N3.frac (466114406124915876769) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G024082E0AtanDown ^ 2)) = N3.frac (-466114406124915876769) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (466114406124915876769) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G024082E0AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G024082E0AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G024082E0AtanH5_exact : hsum (-q11EdgeS004G024082E0AtanDown ^ 2) 5 1 = q11EdgeS004G024082E0AtanH5 := by
  have hBridge1 : q11EdgeS004G024082E0AtanDown = N3.frac (-21589682863) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-21589682863 : Int) * (-21589682863 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (466114406124915876769 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS004G024082E0AtanDown * q11EdgeS004G024082E0AtanDown) = N3.frac (466114406124915876769) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G024082E0AtanDown ^ 2) = (q11EdgeS004G024082E0AtanDown * q11EdgeS004G024082E0AtanDown) := pow_two q11EdgeS004G024082E0AtanDown
  have hBridge8 : (q11EdgeS004G024082E0AtanDown ^ 2) = N3.frac (466114406124915876769) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G024082E0AtanDown ^ 2)) = N3.frac (-466114406124915876769) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (466114406124915876769) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G024082E0AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G024082E0AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-466114406124915876769 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G024082E0AtanDown ^ 2)) * q11EdgeS004G024082E0AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G024082E0AtanDown ^ 2)) * q11EdgeS004G024082E0AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G024082E0AtanDown ^ 2)) * q11EdgeS004G024082E0AtanH6)) = q11EdgeS004G024082E0AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G024082E0AtanDown ^ 2) 5 0 q11EdgeS004G024082E0AtanH6 q11EdgeS004G024082E0AtanH5 q11EdgeS004G024082E0AtanH6_exact hBridge33
private theorem root158SharedFracBridge_0111f9c19767575c : q11EdgeS004G024082E0AtanH4 = N3.frac (826941471329933314719575) (((99 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS004G024082E0AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G024082E0AtanH4_exact : hsum (-q11EdgeS004G024082E0AtanDown ^ 2) 4 2 = q11EdgeS004G024082E0AtanH4 := by
  have hBridge1 : q11EdgeS004G024082E0AtanDown = N3.frac (-21589682863) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-21589682863 : Int) * (-21589682863 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (466114406124915876769 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS004G024082E0AtanDown * q11EdgeS004G024082E0AtanDown) = N3.frac (466114406124915876769) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G024082E0AtanDown ^ 2) = (q11EdgeS004G024082E0AtanDown * q11EdgeS004G024082E0AtanDown) := pow_two q11EdgeS004G024082E0AtanDown
  have hBridge8 : (q11EdgeS004G024082E0AtanDown ^ 2) = N3.frac (466114406124915876769) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G024082E0AtanDown ^ 2)) = N3.frac (-466114406124915876769) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (466114406124915876769) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G024082E0AtanH4 = N3.frac (826941471329933314719575) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_0111f9c19767575c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G024082E0AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-466114406124915876769 : Int) * (1 : Int) * (((11 * 2 ^ 76 : Nat) : Int) : Int) = (-466114406124915876769 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G024082E0AtanDown ^ 2)) * q11EdgeS004G024082E0AtanH5) = N3.frac (-466114406124915876769) (((11 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 76 : Nat) : Int) + (-466114406124915876769 : Int) * 9) * (((99 * 2 ^ 76 : Nat) : Int) : Int) = (826941471329933314719575 : Int) * 9 * ((11 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G024082E0AtanDown ^ 2)) * q11EdgeS004G024082E0AtanH5)) = N3.frac (826941471329933314719575) (((99 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (826941471329933314719575 : Int) * ((99 * 2 ^ 76 : Nat) : Int) = (826941471329933314719575 : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G024082E0AtanDown ^ 2)) * q11EdgeS004G024082E0AtanH5)) = q11EdgeS004G024082E0AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G024082E0AtanDown ^ 2) 4 1 q11EdgeS004G024082E0AtanH5 q11EdgeS004G024082E0AtanH4 q11EdgeS004G024082E0AtanH5_exact hBridge33
private theorem root158SharedFracBridge_b6d29e913f12d4d2 : q11EdgeS004G024082E0AtanH3 = N3.frac (562491940981897000787515585122740437136123290879) (((693 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS004G024082E0AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G024082E0AtanH3_exact : hsum (-q11EdgeS004G024082E0AtanDown ^ 2) 3 3 = q11EdgeS004G024082E0AtanH3 := by
  have hBridge1 : q11EdgeS004G024082E0AtanDown = N3.frac (-21589682863) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-21589682863 : Int) * (-21589682863 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (466114406124915876769 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS004G024082E0AtanDown * q11EdgeS004G024082E0AtanDown) = N3.frac (466114406124915876769) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G024082E0AtanDown ^ 2) = (q11EdgeS004G024082E0AtanDown * q11EdgeS004G024082E0AtanDown) := pow_two q11EdgeS004G024082E0AtanDown
  have hBridge8 : (q11EdgeS004G024082E0AtanDown ^ 2) = N3.frac (466114406124915876769) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G024082E0AtanDown ^ 2)) = N3.frac (-466114406124915876769) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (466114406124915876769) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G024082E0AtanH3 = N3.frac (562491940981897000787515585122740437136123290879) (((693 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_b6d29e913f12d4d2
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G024082E0AtanH4 = N3.frac (826941471329933314719575) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_0111f9c19767575c
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-466114406124915876769 : Int) * (826941471329933314719575 : Int) * (((99 * 2 ^ 152 : Nat) : Int) : Int) = (-385449332809016015937951254179948124492053175 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G024082E0AtanDown ^ 2)) * q11EdgeS004G024082E0AtanH4) = N3.frac (-385449332809016015937951254179948124492053175) (((99 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 152 : Nat) : Int) + (-385449332809016015937951254179948124492053175 : Int) * 7) * (((693 * 2 ^ 152 : Nat) : Int) : Int) = (562491940981897000787515585122740437136123290879 : Int) * 7 * ((99 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G024082E0AtanDown ^ 2)) * q11EdgeS004G024082E0AtanH4)) = N3.frac (562491940981897000787515585122740437136123290879) (((693 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (562491940981897000787515585122740437136123290879 : Int) * ((693 * 2 ^ 152 : Nat) : Int) = (562491940981897000787515585122740437136123290879 : Int) * ((693 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G024082E0AtanDown ^ 2)) * q11EdgeS004G024082E0AtanH4)) = q11EdgeS004G024082E0AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G024082E0AtanDown ^ 2) 3 2 q11EdgeS004G024082E0AtanH4 q11EdgeS004G024082E0AtanH3 q11EdgeS004G024082E0AtanH4_exact hBridge33
private theorem root158SharedFracBridge_9499028ab78c4a8c : q11EdgeS004G024082E0AtanH2 = N3.frac (42517280094323164755282191450849485995089277034550195759242524416408179) (((495 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS004G024082E0AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G024082E0AtanH2_exact : hsum (-q11EdgeS004G024082E0AtanDown ^ 2) 2 4 = q11EdgeS004G024082E0AtanH2 := by
  have hBridge1 : q11EdgeS004G024082E0AtanDown = N3.frac (-21589682863) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-21589682863 : Int) * (-21589682863 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (466114406124915876769 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS004G024082E0AtanDown * q11EdgeS004G024082E0AtanDown) = N3.frac (466114406124915876769) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G024082E0AtanDown ^ 2) = (q11EdgeS004G024082E0AtanDown * q11EdgeS004G024082E0AtanDown) := pow_two q11EdgeS004G024082E0AtanDown
  have hBridge8 : (q11EdgeS004G024082E0AtanDown ^ 2) = N3.frac (466114406124915876769) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G024082E0AtanDown ^ 2)) = N3.frac (-466114406124915876769) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (466114406124915876769) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G024082E0AtanH2 = N3.frac (42517280094323164755282191450849485995089277034550195759242524416408179) (((495 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_9499028ab78c4a8c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G024082E0AtanH3 = N3.frac (562491940981897000787515585122740437136123290879) (((693 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_b6d29e913f12d4d2
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((99 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-466114406124915876769 : Int) * (562491940981897000787515585122740437136123290879 : Int) * (((99 * 2 ^ 228 : Nat) : Int) : Int) = (-37455085288689735894072089397921798390391946150814210165118843669993 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((693 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G024082E0AtanDown ^ 2)) * q11EdgeS004G024082E0AtanH3) = N3.frac (-37455085288689735894072089397921798390391946150814210165118843669993) (((99 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((495 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 228 : Nat) : Int) + (-37455085288689735894072089397921798390391946150814210165118843669993 : Int) * 5) * (((495 * 2 ^ 228 : Nat) : Int) : Int) = (42517280094323164755282191450849485995089277034550195759242524416408179 : Int) * 5 * ((99 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G024082E0AtanDown ^ 2)) * q11EdgeS004G024082E0AtanH3)) = N3.frac (42517280094323164755282191450849485995089277034550195759242524416408179) (((495 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (42517280094323164755282191450849485995089277034550195759242524416408179 : Int) * ((495 * 2 ^ 228 : Nat) : Int) = (42517280094323164755282191450849485995089277034550195759242524416408179 : Int) * ((495 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G024082E0AtanDown ^ 2)) * q11EdgeS004G024082E0AtanH3)) = q11EdgeS004G024082E0AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G024082E0AtanDown ^ 2) 2 3 q11EdgeS004G024082E0AtanH3 q11EdgeS004G024082E0AtanH2 q11EdgeS004G024082E0AtanH3_exact hBridge33
private theorem root158SharedFracBridge_ada04096ea9d3670 : q11EdgeS004G024082E0AtanH1 = N3.frac (5357957060761831118515932594225234444546775622283213332236706564008465670794297712594601378989) (((495 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS004G024082E0AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G024082E0AtanH1_exact : hsum (-q11EdgeS004G024082E0AtanDown ^ 2) 1 5 = q11EdgeS004G024082E0AtanH1 := by
  have hBridge1 : q11EdgeS004G024082E0AtanDown = N3.frac (-21589682863) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-21589682863 : Int) * (-21589682863 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (466114406124915876769 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS004G024082E0AtanDown * q11EdgeS004G024082E0AtanDown) = N3.frac (466114406124915876769) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G024082E0AtanDown ^ 2) = (q11EdgeS004G024082E0AtanDown * q11EdgeS004G024082E0AtanDown) := pow_two q11EdgeS004G024082E0AtanDown
  have hBridge8 : (q11EdgeS004G024082E0AtanDown ^ 2) = N3.frac (466114406124915876769) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G024082E0AtanDown ^ 2)) = N3.frac (-466114406124915876769) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (466114406124915876769) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G024082E0AtanH1 = N3.frac (5357957060761831118515932594225234444546775622283213332236706564008465670794297712594601378989) (((495 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_ada04096ea9d3670
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G024082E0AtanH2 = N3.frac (42517280094323164755282191450849485995089277034550195759242524416408179) (((495 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_9499028ab78c4a8c
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((495 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt22 : (((495 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt23 : (-466114406124915876769 : Int) * (42517280094323164755282191450849485995089277034550195759242524416408179 : Int) * (((495 * 2 ^ 304 : Nat) : Int) : Int) = (-19817916761212149232764023175523900629100936994858369442704222287100960580911191729567693651 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((495 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G024082E0AtanDown ^ 2)) * q11EdgeS004G024082E0AtanH2) = N3.frac (-19817916761212149232764023175523900629100936994858369442704222287100960580911191729567693651) (((495 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((495 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt27 : (((495 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((495 * 2 ^ 304 : Nat) : Int) + (-19817916761212149232764023175523900629100936994858369442704222287100960580911191729567693651 : Int) * 3) * (((495 * 2 ^ 304 : Nat) : Int) : Int) = (5357957060761831118515932594225234444546775622283213332236706564008465670794297712594601378989 : Int) * 3 * ((495 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G024082E0AtanDown ^ 2)) * q11EdgeS004G024082E0AtanH2)) = N3.frac (5357957060761831118515932594225234444546775622283213332236706564008465670794297712594601378989) (((495 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (5357957060761831118515932594225234444546775622283213332236706564008465670794297712594601378989 : Int) * ((495 * 2 ^ 304 : Nat) : Int) = (5357957060761831118515932594225234444546775622283213332236706564008465670794297712594601378989 : Int) * ((495 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G024082E0AtanDown ^ 2)) * q11EdgeS004G024082E0AtanH2)) = q11EdgeS004G024082E0AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G024082E0AtanDown ^ 2) 1 4 q11EdgeS004G024082E0AtanH2 q11EdgeS004G024082E0AtanH1 q11EdgeS004G024082E0AtanH2_exact hBridge33
private theorem root158SharedFracBridge_8052b7ac402d8e9e : q11EdgeS004G024082E0AtanH0 = N3.frac (1216502145727534399906667715234240392241220423554723796755834110895345892058293182755729963504513473216808586060310579) (((495 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS004G024082E0AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G024082E0AtanH0_exact : hsum (-q11EdgeS004G024082E0AtanDown ^ 2) 0 6 = q11EdgeS004G024082E0AtanH0 := by
  have hBridge1 : q11EdgeS004G024082E0AtanDown = N3.frac (-21589682863) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-21589682863 : Int) * (-21589682863 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (466114406124915876769 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS004G024082E0AtanDown * q11EdgeS004G024082E0AtanDown) = N3.frac (466114406124915876769) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G024082E0AtanDown ^ 2) = (q11EdgeS004G024082E0AtanDown * q11EdgeS004G024082E0AtanDown) := pow_two q11EdgeS004G024082E0AtanDown
  have hBridge8 : (q11EdgeS004G024082E0AtanDown ^ 2) = N3.frac (466114406124915876769) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G024082E0AtanDown ^ 2)) = N3.frac (-466114406124915876769) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (466114406124915876769) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G024082E0AtanH0 = N3.frac (1216502145727534399906667715234240392241220423554723796755834110895345892058293182755729963504513473216808586060310579) (((495 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_8052b7ac402d8e9e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G024082E0AtanH1 = N3.frac (5357957060761831118515932594225234444546775622283213332236706564008465670794297712594601378989) (((495 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_ada04096ea9d3670
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((495 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt22 : (((495 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt23 : (-466114406124915876769 : Int) * (5357957060761831118515932594225234444546775622283213332236706564008465670794297712594601378989 : Int) * (((495 * 2 ^ 380 : Nat) : Int) : Int) = (-2497420973419800723215087863952659853434010125300959533816216298506125247401770534898898755988604420646467389806541 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((495 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G024082E0AtanDown ^ 2)) * q11EdgeS004G024082E0AtanH1) = N3.frac (-2497420973419800723215087863952659853434010125300959533816216298506125247401770534898898755988604420646467389806541) (((495 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((495 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt27 : (((495 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((495 * 2 ^ 380 : Nat) : Int) + (-2497420973419800723215087863952659853434010125300959533816216298506125247401770534898898755988604420646467389806541 : Int) * 1) * (((495 * 2 ^ 380 : Nat) : Int) : Int) = (1216502145727534399906667715234240392241220423554723796755834110895345892058293182755729963504513473216808586060310579 : Int) * 1 * ((495 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G024082E0AtanDown ^ 2)) * q11EdgeS004G024082E0AtanH1)) = N3.frac (1216502145727534399906667715234240392241220423554723796755834110895345892058293182755729963504513473216808586060310579) (((495 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (1216502145727534399906667715234240392241220423554723796755834110895345892058293182755729963504513473216808586060310579 : Int) * ((495 * 2 ^ 380 : Nat) : Int) = (1216502145727534399906667715234240392241220423554723796755834110895345892058293182755729963504513473216808586060310579 : Int) * ((495 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G024082E0AtanDown ^ 2)) * q11EdgeS004G024082E0AtanH1)) = q11EdgeS004G024082E0AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G024082E0AtanDown ^ 2) 0 5 q11EdgeS004G024082E0AtanH1 q11EdgeS004G024082E0AtanH0 q11EdgeS004G024082E0AtanH1_exact hBridge33
theorem q11EdgeS004G024082E0AtanP0_exact : (q11EdgeS004G024082E0AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G024082E0AtanP0 := by
  have hBridge1 : q11EdgeS004G024082E0AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G024082E0AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_0c341b0104427fcf : q11EdgeS004G024082E0AtanP1 = N3.frac (466114406124915876769) (((1 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS004G024082E0AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G024082E0AtanP1_exact : (q11EdgeS004G024082E0AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G024082E0AtanP1 := by
  have hBridge1 : q11EdgeS004G024082E0AtanP1 = N3.frac (466114406124915876769) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_0c341b0104427fcf
  have hBridge2 : q11EdgeS004G024082E0AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G024082E0AtanDown = N3.frac (-21589682863) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-21589682863 : Int) * (-21589682863 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (466114406124915876769 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS004G024082E0AtanDown * q11EdgeS004G024082E0AtanDown) = N3.frac (466114406124915876769) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G024082E0AtanDown ^ 2) = (q11EdgeS004G024082E0AtanDown * q11EdgeS004G024082E0AtanDown) := pow_two q11EdgeS004G024082E0AtanDown
  have hBridge10 : (q11EdgeS004G024082E0AtanDown ^ 2) = N3.frac (466114406124915876769) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (466114406124915876769 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (466114406124915876769 : Int) * 1 * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G024082E0AtanP0 * (q11EdgeS004G024082E0AtanDown ^ 2)) = N3.frac (466114406124915876769) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (466114406124915876769 : Int) * ((1 * 2 ^ 76 : Nat) : Int) = (466114406124915876769 : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G024082E0AtanP0 * (q11EdgeS004G024082E0AtanDown ^ 2)) = q11EdgeS004G024082E0AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G024082E0AtanDown ^ 2) 0 q11EdgeS004G024082E0AtanP0 q11EdgeS004G024082E0AtanP1 q11EdgeS004G024082E0AtanP0_exact hBridge19
private theorem root158SharedFracBridge_64a577c179678c5d : q11EdgeS004G024082E0AtanP2 = N3.frac (217262639597183015415907244696967993879361) (((1 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS004G024082E0AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G024082E0AtanP2_exact : (q11EdgeS004G024082E0AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G024082E0AtanP2 := by
  have hBridge1 : q11EdgeS004G024082E0AtanP2 = N3.frac (217262639597183015415907244696967993879361) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_64a577c179678c5d
  have hBridge2 : q11EdgeS004G024082E0AtanP1 = N3.frac (466114406124915876769) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_0c341b0104427fcf
  have hBridge3 : q11EdgeS004G024082E0AtanDown = N3.frac (-21589682863) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-21589682863 : Int) * (-21589682863 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (466114406124915876769 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS004G024082E0AtanDown * q11EdgeS004G024082E0AtanDown) = N3.frac (466114406124915876769) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G024082E0AtanDown ^ 2) = (q11EdgeS004G024082E0AtanDown * q11EdgeS004G024082E0AtanDown) := pow_two q11EdgeS004G024082E0AtanDown
  have hBridge10 : (q11EdgeS004G024082E0AtanDown ^ 2) = N3.frac (466114406124915876769) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (466114406124915876769 : Int) * (466114406124915876769 : Int) * (((1 * 2 ^ 152 : Nat) : Int) : Int) = (217262639597183015415907244696967993879361 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G024082E0AtanP1 * (q11EdgeS004G024082E0AtanDown ^ 2)) = N3.frac (217262639597183015415907244696967993879361) (((1 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (217262639597183015415907244696967993879361 : Int) * ((1 * 2 ^ 152 : Nat) : Int) = (217262639597183015415907244696967993879361 : Int) * ((1 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G024082E0AtanP1 * (q11EdgeS004G024082E0AtanDown ^ 2)) = q11EdgeS004G024082E0AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G024082E0AtanDown ^ 2) 1 q11EdgeS004G024082E0AtanP1 q11EdgeS004G024082E0AtanP2 q11EdgeS004G024082E0AtanP1_exact hBridge19
private theorem root158SharedFracBridge_fbe9d9feafe599ec : q11EdgeS004G024082E0AtanP3 = N3.frac (101269246228972593618303821666257183128990770845937404928464609) (((1 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS004G024082E0AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G024082E0AtanP3_exact : (q11EdgeS004G024082E0AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G024082E0AtanP3 := by
  have hBridge1 : q11EdgeS004G024082E0AtanP3 = N3.frac (101269246228972593618303821666257183128990770845937404928464609) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_fbe9d9feafe599ec
  have hBridge2 : q11EdgeS004G024082E0AtanP2 = N3.frac (217262639597183015415907244696967993879361) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_64a577c179678c5d
  have hBridge3 : q11EdgeS004G024082E0AtanDown = N3.frac (-21589682863) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-21589682863 : Int) * (-21589682863 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (466114406124915876769 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS004G024082E0AtanDown * q11EdgeS004G024082E0AtanDown) = N3.frac (466114406124915876769) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G024082E0AtanDown ^ 2) = (q11EdgeS004G024082E0AtanDown * q11EdgeS004G024082E0AtanDown) := pow_two q11EdgeS004G024082E0AtanDown
  have hBridge10 : (q11EdgeS004G024082E0AtanDown ^ 2) = N3.frac (466114406124915876769) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (217262639597183015415907244696967993879361 : Int) * (466114406124915876769 : Int) * (((1 * 2 ^ 228 : Nat) : Int) : Int) = (101269246228972593618303821666257183128990770845937404928464609 : Int) * ((1 * 2 ^ 152 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G024082E0AtanP2 * (q11EdgeS004G024082E0AtanDown ^ 2)) = N3.frac (101269246228972593618303821666257183128990770845937404928464609) (((1 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (101269246228972593618303821666257183128990770845937404928464609 : Int) * ((1 * 2 ^ 228 : Nat) : Int) = (101269246228972593618303821666257183128990770845937404928464609 : Int) * ((1 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G024082E0AtanP2 * (q11EdgeS004G024082E0AtanDown ^ 2)) = q11EdgeS004G024082E0AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G024082E0AtanDown ^ 2) 2 q11EdgeS004G024082E0AtanP2 q11EdgeS004G024082E0AtanP3 q11EdgeS004G024082E0AtanP2_exact hBridge19
private theorem root158SharedFracBridge_761bc6e695f3761d : q11EdgeS004G024082E0AtanP4 = N3.frac (47203054564735437147102935025399753167466689065538307973742188474388992358221768321) (((1 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS004G024082E0AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G024082E0AtanP4_exact : (q11EdgeS004G024082E0AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G024082E0AtanP4 := by
  have hBridge1 : q11EdgeS004G024082E0AtanP4 = N3.frac (47203054564735437147102935025399753167466689065538307973742188474388992358221768321) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_761bc6e695f3761d
  have hBridge2 : q11EdgeS004G024082E0AtanP3 = N3.frac (101269246228972593618303821666257183128990770845937404928464609) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_fbe9d9feafe599ec
  have hBridge3 : q11EdgeS004G024082E0AtanDown = N3.frac (-21589682863) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-21589682863 : Int) * (-21589682863 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (466114406124915876769 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS004G024082E0AtanDown * q11EdgeS004G024082E0AtanDown) = N3.frac (466114406124915876769) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G024082E0AtanDown ^ 2) = (q11EdgeS004G024082E0AtanDown * q11EdgeS004G024082E0AtanDown) := pow_two q11EdgeS004G024082E0AtanDown
  have hBridge10 : (q11EdgeS004G024082E0AtanDown ^ 2) = N3.frac (466114406124915876769) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (101269246228972593618303821666257183128990770845937404928464609 : Int) * (466114406124915876769 : Int) * (((1 * 2 ^ 304 : Nat) : Int) : Int) = (47203054564735437147102935025399753167466689065538307973742188474388992358221768321 : Int) * ((1 * 2 ^ 228 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G024082E0AtanP3 * (q11EdgeS004G024082E0AtanDown ^ 2)) = N3.frac (47203054564735437147102935025399753167466689065538307973742188474388992358221768321) (((1 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (47203054564735437147102935025399753167466689065538307973742188474388992358221768321 : Int) * ((1 * 2 ^ 304 : Nat) : Int) = (47203054564735437147102935025399753167466689065538307973742188474388992358221768321 : Int) * ((1 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G024082E0AtanP3 * (q11EdgeS004G024082E0AtanDown ^ 2)) = q11EdgeS004G024082E0AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G024082E0AtanDown ^ 2) 3 q11EdgeS004G024082E0AtanP3 q11EdgeS004G024082E0AtanP4 q11EdgeS004G024082E0AtanP3_exact hBridge19
private theorem root158SharedFracBridge_a485f2d5ff19be9a : q11EdgeS004G024082E0AtanP5 = N3.frac (22002023745723657780101093979975656017191403750200369842649126821376620689234226239202245441559304034849) (((1 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS004G024082E0AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G024082E0AtanP5_exact : (q11EdgeS004G024082E0AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G024082E0AtanP5 := by
  have hBridge1 : q11EdgeS004G024082E0AtanP5 = N3.frac (22002023745723657780101093979975656017191403750200369842649126821376620689234226239202245441559304034849) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_a485f2d5ff19be9a
  have hBridge2 : q11EdgeS004G024082E0AtanP4 = N3.frac (47203054564735437147102935025399753167466689065538307973742188474388992358221768321) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_761bc6e695f3761d
  have hBridge3 : q11EdgeS004G024082E0AtanDown = N3.frac (-21589682863) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-21589682863 : Int) * (-21589682863 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (466114406124915876769 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS004G024082E0AtanDown * q11EdgeS004G024082E0AtanDown) = N3.frac (466114406124915876769) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G024082E0AtanDown ^ 2) = (q11EdgeS004G024082E0AtanDown * q11EdgeS004G024082E0AtanDown) := pow_two q11EdgeS004G024082E0AtanDown
  have hBridge10 : (q11EdgeS004G024082E0AtanDown ^ 2) = N3.frac (466114406124915876769) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (47203054564735437147102935025399753167466689065538307973742188474388992358221768321 : Int) * (466114406124915876769 : Int) * (((1 * 2 ^ 380 : Nat) : Int) : Int) = (22002023745723657780101093979975656017191403750200369842649126821376620689234226239202245441559304034849 : Int) * ((1 * 2 ^ 304 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G024082E0AtanP4 * (q11EdgeS004G024082E0AtanDown ^ 2)) = N3.frac (22002023745723657780101093979975656017191403750200369842649126821376620689234226239202245441559304034849) (((1 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (22002023745723657780101093979975656017191403750200369842649126821376620689234226239202245441559304034849 : Int) * ((1 * 2 ^ 380 : Nat) : Int) = (22002023745723657780101093979975656017191403750200369842649126821376620689234226239202245441559304034849 : Int) * ((1 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G024082E0AtanP4 * (q11EdgeS004G024082E0AtanDown ^ 2)) = q11EdgeS004G024082E0AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G024082E0AtanDown ^ 2) 4 q11EdgeS004G024082E0AtanP4 q11EdgeS004G024082E0AtanP5 q11EdgeS004G024082E0AtanP4_exact hBridge19
private theorem root158SharedFracBridge_3ccbaad9f05a9f19 : q11EdgeS004G024082E0AtanP6 = N3.frac (10255460231784279873208528266413565154878223747994232506532865073087213901374256583309406997731876722422958948716602165522881) (((1 * 2 ^ 456 : Nat) : Int)) := by simp only [q11EdgeS004G024082E0AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G024082E0AtanP6_exact : (q11EdgeS004G024082E0AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G024082E0AtanP6 := by
  have hBridge1 : q11EdgeS004G024082E0AtanP6 = N3.frac (10255460231784279873208528266413565154878223747994232506532865073087213901374256583309406997731876722422958948716602165522881) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_3ccbaad9f05a9f19
  have hBridge2 : q11EdgeS004G024082E0AtanP5 = N3.frac (22002023745723657780101093979975656017191403750200369842649126821376620689234226239202245441559304034849) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_a485f2d5ff19be9a
  have hBridge3 : q11EdgeS004G024082E0AtanDown = N3.frac (-21589682863) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-21589682863 : Int) * (-21589682863 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (466114406124915876769 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS004G024082E0AtanDown * q11EdgeS004G024082E0AtanDown) = N3.frac (466114406124915876769) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G024082E0AtanDown ^ 2) = (q11EdgeS004G024082E0AtanDown * q11EdgeS004G024082E0AtanDown) := pow_two q11EdgeS004G024082E0AtanDown
  have hBridge10 : (q11EdgeS004G024082E0AtanDown ^ 2) = N3.frac (466114406124915876769) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (22002023745723657780101093979975656017191403750200369842649126821376620689234226239202245441559304034849 : Int) * (466114406124915876769 : Int) * (((1 * 2 ^ 456 : Nat) : Int) : Int) = (10255460231784279873208528266413565154878223747994232506532865073087213901374256583309406997731876722422958948716602165522881 : Int) * ((1 * 2 ^ 380 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G024082E0AtanP5 * (q11EdgeS004G024082E0AtanDown ^ 2)) = N3.frac (10255460231784279873208528266413565154878223747994232506532865073087213901374256583309406997731876722422958948716602165522881) (((1 * 2 ^ 456 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (10255460231784279873208528266413565154878223747994232506532865073087213901374256583309406997731876722422958948716602165522881 : Int) * ((1 * 2 ^ 456 : Nat) : Int) = (10255460231784279873208528266413565154878223747994232506532865073087213901374256583309406997731876722422958948716602165522881 : Int) * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G024082E0AtanP5 * (q11EdgeS004G024082E0AtanDown ^ 2)) = q11EdgeS004G024082E0AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G024082E0AtanDown ^ 2) 5 q11EdgeS004G024082E0AtanP5 q11EdgeS004G024082E0AtanP6 q11EdgeS004G024082E0AtanP5_exact hBridge19
def q11EdgeS004G024082E0AtanSeries : QI := ⟨((-25797769910220766156985249268239019367357615844797619716787938837677898336646176689829406455624484473614078622955371985884692849083133635083746512101921 : Rat) / (6435 * 2 ^ 494)), ((-25797769909921205698758668378670845358401236605723782000557650856526521974184333630370958448873914971652397468177872054657361855634586332495991364754911 : Rat) / (6435 * 2 ^ 494))⟩
def q11EdgeS004G024082E0AtanShifted : QI := ⟨((12092799663216921803802448412168223182734365306827279123572710272153138537490016682686739483630114494074358925860573897320131763173203404567835190357664292367798477231 : Rat) / (613689422607421875 * 2 ^ 494)), ((2418559932649098023071198874439688669569617462760720454550401747230665332667126430547414672230343916344306179099533127314413192558817575465845748221083717359890469597 : Rat) / (122737884521484375 * 2 ^ 494))⟩
def q11EdgeS004G024082E0AtanPositive : QI := ⟨((7442335845147109528362572390056075133354467547159845354072683243523043725662209553873619675652900730735688169868331170829241535146955750610552731708318729448024042787 : Rat) / (122737884521484375 * 2 ^ 494)), ((37211679225764115953523348940945622472580908009757729803741872721053290264748684138130848405311930551993379770331978615541997237088212066582377582129162161327602032209 : Rat) / (613689422607421875 * 2 ^ 494))⟩
def q11EdgeS004G024082E0AtanValue : QI := ⟨((651752346601 : Rat) / 549755813888), ((325876173301 : Rat) / 274877906944)⟩
private theorem root158SharedFracBridge_d248ff7e2fff1d45 : q11EdgeS004G024082E0AtanSeries.lo = N3.frac (-25797769910220766156985249268239019367357615844797619716787938837677898336646176689829406455624484473614078622955371985884692849083133635083746512101921) (((6435 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS004G024082E0AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_dc5e2abe904b17d8 : q11EdgeS004G024082E0AtanSeries.hi = N3.frac (-25797769909921205698758668378670845358401236605723782000557650856526521974184333630370958448873914971652397468177872054657361855634586332495991364754911) (((6435 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS004G024082E0AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G024082E0AtanSeries_exact : atser q11EdgeS004G024082E0AtanRatio = q11EdgeS004G024082E0AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G024082E0AtanRatio q11EdgeS004G024082E0AtanDown q11EdgeS004G024082E0AtanUp q11EdgeS004G024082E0AtanH0 q11EdgeS004G024082E0AtanP6 q11EdgeS004G024082E0AtanSeries
    q11EdgeS004G024082E0AtanDown_exact q11EdgeS004G024082E0AtanUp_exact q11EdgeS004G024082E0AtanH0_exact q11EdgeS004G024082E0AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G024082E0AtanDown = N3.frac (-21589682863) (274877906944) := rfl
  have hBridge5 : q11EdgeS004G024082E0AtanUp = N3.frac (-86358731451) (1099511627776) := rfl
  have hBridge6 : q11EdgeS004G024082E0AtanH0 = N3.frac (1216502145727534399906667715234240392241220423554723796755834110895345892058293182755729963504513473216808586060310579) (((495 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_8052b7ac402d8e9e
  have hBridge7 : q11EdgeS004G024082E0AtanP6 = N3.frac (10255460231784279873208528266413565154878223747994232506532865073087213901374256583309406997731876722422958948716602165522881) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_3ccbaad9f05a9f19
  have hInt8 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-21589682863 : Int) * 1 < (0 : Int) * 274877906944 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 21589682862 rfl
  have hBridge11 : q11EdgeS004G024082E0AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((495 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt14 : (((495 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt15 : (-21589682863 : Int) * (1216502145727534399906667715234240392241220423554723796755834110895345892058293182755729963504513473216808586060310579 : Int) * (((495 * 2 ^ 418 : Nat) : Int) : Int) = (-26263895528416478100907972771028043827192674740625021897517726699268090792228380124771110308129009955861541814017547991893907677 : Int) * 274877906944 * ((495 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G024082E0AtanDown * q11EdgeS004G024082E0AtanH0) = N3.frac (-26263895528416478100907972771028043827192674740625021897517726699268090792228380124771110308129009955861541814017547991893907677) (((495 * 2 ^ 418 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS004G024082E0AtanDown) = N3.frac (21589682863) (274877906944) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-21589682863) (274877906944))
  have hInt18 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (21589682863 : Int) * (10255460231784279873208528266413565154878223747994232506532865073087213901374256583309406997731876722422958948716602165522881 : Int) * (((1 * 2 ^ 494 : Nat) : Int) : Int) = (221412134018331075091405975538840046095008328103950712169130132614722264470915159506040036085624178742923564652859321616578033360088303 : Int) * 274877906944 * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS004G024082E0AtanDown) * q11EdgeS004G024082E0AtanP6) = N3.frac (221412134018331075091405975538840046095008328103950712169130132614722264470915159506040036085624178742923564652859321616578033360088303) (((1 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (221412134018331075091405975538840046095008328103950712169130132614722264470915159506040036085624178742923564652859321616578033360088303 : Int) * 1 * (((13 * 2 ^ 494 : Nat) : Int) : Int) = (221412134018331075091405975538840046095008328103950712169130132614722264470915159506040036085624178742923564652859321616578033360088303 : Int) * ((1 * 2 ^ 494 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS004G024082E0AtanDown) * q11EdgeS004G024082E0AtanP6) / (13 : Rat)) = N3.frac (221412134018331075091405975538840046095008328103950712169130132614722264470915159506040036085624178742923564652859321616578033360088303) (((13 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((495 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((6435 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt33 : ((-26263895528416478100907972771028043827192674740625021897517726699268090792228380124771110308129009955861541814017547991893907677 : Int) * ((13 * 2 ^ 494 : Nat) : Int) - (221412134018331075091405975538840046095008328103950712169130132614722264470915159506040036085624178742923564652859321616578033360088303 : Int) * ((495 * 2 ^ 418 : Nat) : Int)) * (((6435 * 2 ^ 494 : Nat) : Int) : Int) = (-25797769910220766156985249268239019367357615844797619716787938837677898336646176689829406455624484473614078622955371985884692849083133635083746512101921 : Int) * ((495 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS004G024082E0AtanDown * q11EdgeS004G024082E0AtanH0) - (((-q11EdgeS004G024082E0AtanDown) * q11EdgeS004G024082E0AtanP6) / (13 : Rat))) = N3.frac (-25797769910220766156985249268239019367357615844797619716787938837677898336646176689829406455624484473614078622955371985884692849083133635083746512101921) (((6435 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((495 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt36 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((6435 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt38 : ((-26263895528416478100907972771028043827192674740625021897517726699268090792228380124771110308129009955861541814017547991893907677 : Int) * ((13 * 2 ^ 494 : Nat) : Int) + (221412134018331075091405975538840046095008328103950712169130132614722264470915159506040036085624178742923564652859321616578033360088303 : Int) * ((495 * 2 ^ 418 : Nat) : Int)) * (((6435 * 2 ^ 494 : Nat) : Int) : Int) = (-25797769910220546958972571120474678875441832393151985658543115926472850897814888114787580249616573493978353855018416491555686518354733222830720024681951 : Int) * ((495 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS004G024082E0AtanDown * q11EdgeS004G024082E0AtanH0) + (((-q11EdgeS004G024082E0AtanDown) * q11EdgeS004G024082E0AtanP6) / (13 : Rat))) = N3.frac (-25797769910220546958972571120474678875441832393151985658543115926472850897814888114787580249616573493978353855018416491555686518354733222830720024681951) (((6435 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-86358731451 : Int) * 274877906944 - (-21589682863 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge44 : (q11EdgeS004G024082E0AtanUp - q11EdgeS004G024082E0AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((6435 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((6435 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt48 : ((-25797769910220546958972571120474678875441832393151985658543115926472850897814888114787580249616573493978353855018416491555686518354733222830720024681951 : Int) * 1099511627776 + (1 : Int) * ((6435 * 2 ^ 494 : Nat) : Int)) * (((6435 * 2 ^ 494 : Nat) : Int) : Int) = (-25797769909921205698758668378670845358401236605723782000557650856526521974184333630370958448873914971652397468177872054657361855634586332495991364754911 : Int) * ((6435 * 2 ^ 494 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS004G024082E0AtanDown * q11EdgeS004G024082E0AtanH0) + (((-q11EdgeS004G024082E0AtanDown) * q11EdgeS004G024082E0AtanP6) / (13 : Rat))) + (q11EdgeS004G024082E0AtanUp - q11EdgeS004G024082E0AtanDown)) = N3.frac (-25797769909921205698758668378670845358401236605723782000557650856526521974184333630370958448873914971652397468177872054657361855634586332495991364754911) (((6435 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS004G024082E0AtanSeries.lo = N3.frac (-25797769910220766156985249268239019367357615844797619716787938837677898336646176689829406455624484473614078622955371985884692849083133635083746512101921) (((6435 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_d248ff7e2fff1d45
  have hBridge53 : q11EdgeS004G024082E0AtanSeries.hi = N3.frac (-25797769909921205698758668378670845358401236605723782000557650856526521974184333630370958448873914971652397468177872054657361855634586332495991364754911) (((6435 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_dc5e2abe904b17d8
  have hInt54 : (((6435 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt55 : (((6435 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt56 : (-25797769910220766156985249268239019367357615844797619716787938837677898336646176689829406455624484473614078622955371985884692849083133635083746512101921 : Int) * ((6435 * 2 ^ 494 : Nat) : Int) = (-25797769910220766156985249268239019367357615844797619716787938837677898336646176689829406455624484473614078622955371985884692849083133635083746512101921 : Int) * ((6435 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS004G024082E0AtanDown * q11EdgeS004G024082E0AtanH0) - (((-q11EdgeS004G024082E0AtanDown) * q11EdgeS004G024082E0AtanP6) / (13 : Rat))) = q11EdgeS004G024082E0AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((6435 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt59 : (((6435 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt60 : (-25797769909921205698758668378670845358401236605723782000557650856526521974184333630370958448873914971652397468177872054657361855634586332495991364754911 : Int) * ((6435 * 2 ^ 494 : Nat) : Int) = (-25797769909921205698758668378670845358401236605723782000557650856526521974184333630370958448873914971652397468177872054657361855634586332495991364754911 : Int) * ((6435 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS004G024082E0AtanDown * q11EdgeS004G024082E0AtanH0) + (((-q11EdgeS004G024082E0AtanDown) * q11EdgeS004G024082E0AtanP6) / (13 : Rat))) + (q11EdgeS004G024082E0AtanUp - q11EdgeS004G024082E0AtanDown)) = q11EdgeS004G024082E0AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_b2d25272180955e3 : q11EdgeS004G024082E0AtanShifted.lo = N3.frac (12092799663216921803802448412168223182734365306827279123572710272153138537490016682686739483630114494074358925860573897320131763173203404567835190357664292367798477231) (((613689422607421875 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS004G024082E0AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_09709f2e34d295b5 : q11EdgeS004G024082E0AtanShifted.hi = N3.frac (2418559932649098023071198874439688669569617462760720454550401747230665332667126430547414672230343916344306179099533127314413192558817575465845748221083717359890469597) (((122737884521484375 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS004G024082E0AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G024082E0AtanShifted_exact : atanS q11EdgeS004G024082E0AtanReduced = q11EdgeS004G024082E0AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G024082E0AtanReduced q11EdgeS004G024082E0AtanRatio q11EdgeS004G024082E0AtanIndex q11EdgeS004G024082E0AtanSeries q11EdgeS004G024082E0AtanShifted
    q11EdgeS004G024082E0AtanIndex_exact q11EdgeS004G024082E0AtanRatio_exact q11EdgeS004G024082E0AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 2).lo = N3.frac (463647609000806116214) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 2).hi = N3.frac (463647609000806116215) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS004G024082E0AtanSeries.lo = N3.frac (-25797769910220766156985249268239019367357615844797619716787938837677898336646176689829406455624484473614078622955371985884692849083133635083746512101921) (((6435 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_d248ff7e2fff1d45
  have hBridge9 : q11EdgeS004G024082E0AtanSeries.hi = N3.frac (-25797769909921205698758668378670845358401236605723782000557650856526521974184333630370958448873914971652397468177872054657361855634586332495991364754911) (((6435 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_dc5e2abe904b17d8
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((6435 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt12 : (((613689422607421875 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt13 : ((463647609000806116214 : Int) * ((6435 * 2 ^ 494 : Nat) : Int) + (-25797769910220766156985249268239019367357615844797619716787938837677898336646176689829406455624484473614078622955371985884692849083133635083746512101921 : Int) * 1000000000000000000000) * (((613689422607421875 * 2 ^ 494 : Nat) : Int) : Int) = (12092799663216921803802448412168223182734365306827279123572710272153138537490016682686739483630114494074358925860573897320131763173203404567835190357664292367798477231 : Int) * 1000000000000000000000 * ((6435 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 2).lo + q11EdgeS004G024082E0AtanSeries.lo) = N3.frac (12092799663216921803802448412168223182734365306827279123572710272153138537490016682686739483630114494074358925860573897320131763173203404567835190357664292367798477231) (((613689422607421875 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((6435 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt17 : (((122737884521484375 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt18 : ((463647609000806116215 : Int) * ((6435 * 2 ^ 494 : Nat) : Int) + (-25797769909921205698758668378670845358401236605723782000557650856526521974184333630370958448873914971652397468177872054657361855634586332495991364754911 : Int) * 1000000000000000000000) * (((122737884521484375 * 2 ^ 494 : Nat) : Int) : Int) = (2418559932649098023071198874439688669569617462760720454550401747230665332667126430547414672230343916344306179099533127314413192558817575465845748221083717359890469597 : Int) * 1000000000000000000000 * ((6435 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 2).hi + q11EdgeS004G024082E0AtanSeries.hi) = N3.frac (2418559932649098023071198874439688669569617462760720454550401747230665332667126430547414672230343916344306179099533127314413192558817575465845748221083717359890469597) (((122737884521484375 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS004G024082E0AtanShifted.lo = N3.frac (12092799663216921803802448412168223182734365306827279123572710272153138537490016682686739483630114494074358925860573897320131763173203404567835190357664292367798477231) (((613689422607421875 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_b2d25272180955e3
  have hBridge21 : q11EdgeS004G024082E0AtanShifted.hi = N3.frac (2418559932649098023071198874439688669569617462760720454550401747230665332667126430547414672230343916344306179099533127314413192558817575465845748221083717359890469597) (((122737884521484375 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_09709f2e34d295b5
  have hInt22 : (((613689422607421875 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt23 : (((613689422607421875 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt24 : (12092799663216921803802448412168223182734365306827279123572710272153138537490016682686739483630114494074358925860573897320131763173203404567835190357664292367798477231 : Int) * ((613689422607421875 * 2 ^ 494 : Nat) : Int) = (12092799663216921803802448412168223182734365306827279123572710272153138537490016682686739483630114494074358925860573897320131763173203404567835190357664292367798477231 : Int) * ((613689422607421875 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 2).lo + q11EdgeS004G024082E0AtanSeries.lo) = q11EdgeS004G024082E0AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((122737884521484375 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt27 : (((122737884521484375 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt28 : (2418559932649098023071198874439688669569617462760720454550401747230665332667126430547414672230343916344306179099533127314413192558817575465845748221083717359890469597 : Int) * ((122737884521484375 * 2 ^ 494 : Nat) : Int) = (2418559932649098023071198874439688669569617462760720454550401747230665332667126430547414672230343916344306179099533127314413192558817575465845748221083717359890469597 : Int) * ((122737884521484375 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 2).hi + q11EdgeS004G024082E0AtanSeries.hi) = q11EdgeS004G024082E0AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS004G024082E0AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_9e3662c81965837c : q11EdgeS004G024082E0AtanPositive.lo = N3.frac (7442335845147109528362572390056075133354467547159845354072683243523043725662209553873619675652900730735688169868331170829241535146955750610552731708318729448024042787) (((122737884521484375 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS004G024082E0AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_0b152a296a2cd11c : q11EdgeS004G024082E0AtanPositive.hi = N3.frac (37211679225764115953523348940945622472580908009757729803741872721053290264748684138130848405311930551993379770331978615541997237088212066582377582129162161327602032209) (((613689422607421875 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS004G024082E0AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G024082E0AtanPositive_exact : atanP q11EdgeS004G024082E0AtanMagnitude = q11EdgeS004G024082E0AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G024082E0AtanMagnitude q11EdgeS004G024082E0AtanReduced q11EdgeS004G024082E0AtanShifted q11EdgeS004G024082E0AtanPositive
    q11EdgeS004G024082E0AtanReduced_exact q11EdgeS004G024082E0AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G024082E0AtanMagnitude = N3.frac (11898625880817962885449) (4825266453950000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (4825266453950000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4825266453949999999999 rfl
  have hInt7 : (1 : Int) * 4825266453950000000000 < (11898625880817962885449 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7073359426867962885448 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS004G024082E0AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS004G024082E0AtanShifted.lo = N3.frac (12092799663216921803802448412168223182734365306827279123572710272153138537490016682686739483630114494074358925860573897320131763173203404567835190357664292367798477231) (((613689422607421875 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_b2d25272180955e3
  have hBridge24 : q11EdgeS004G024082E0AtanShifted.hi = N3.frac (2418559932649098023071198874439688669569617462760720454550401747230665332667126430547414672230343916344306179099533127314413192558817575465845748221083717359890469597) (((122737884521484375 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_09709f2e34d295b5
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((122737884521484375 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt32 : (((122737884521484375 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt33 : ((157079632679489661923 : Int) * ((122737884521484375 * 2 ^ 494 : Nat) : Int) - (2418559932649098023071198874439688669569617462760720454550401747230665332667126430547414672230343916344306179099533127314413192558817575465845748221083717359890469597 : Int) * 100000000000000000000) * (((122737884521484375 * 2 ^ 494 : Nat) : Int) : Int) = (7442335845147109528362572390056075133354467547159845354072683243523043725662209553873619675652900730735688169868331170829241535146955750610552731708318729448024042787 : Int) * 100000000000000000000 * ((122737884521484375 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G024082E0AtanShifted.hi) = N3.frac (7442335845147109528362572390056075133354467547159845354072683243523043725662209553873619675652900730735688169868331170829241535146955750610552731708318729448024042787) (((122737884521484375 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((613689422607421875 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt42 : (((613689422607421875 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt43 : ((314159265358979323847 : Int) * ((613689422607421875 * 2 ^ 494 : Nat) : Int) - (12092799663216921803802448412168223182734365306827279123572710272153138537490016682686739483630114494074358925860573897320131763173203404567835190357664292367798477231 : Int) * 200000000000000000000) * (((613689422607421875 * 2 ^ 494 : Nat) : Int) : Int) = (37211679225764115953523348940945622472580908009757729803741872721053290264748684138130848405311930551993379770331978615541997237088212066582377582129162161327602032209 : Int) * 200000000000000000000 * ((613689422607421875 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G024082E0AtanShifted.lo) = N3.frac (37211679225764115953523348940945622472580908009757729803741872721053290264748684138130848405311930551993379770331978615541997237088212066582377582129162161327602032209) (((613689422607421875 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS004G024082E0AtanPositive.lo = N3.frac (7442335845147109528362572390056075133354467547159845354072683243523043725662209553873619675652900730735688169868331170829241535146955750610552731708318729448024042787) (((122737884521484375 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_9e3662c81965837c
  have hBridge46 : q11EdgeS004G024082E0AtanPositive.hi = N3.frac (37211679225764115953523348940945622472580908009757729803741872721053290264748684138130848405311930551993379770331978615541997237088212066582377582129162161327602032209) (((613689422607421875 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_0b152a296a2cd11c
  have hInt47 : (((122737884521484375 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt48 : (((122737884521484375 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt49 : (7442335845147109528362572390056075133354467547159845354072683243523043725662209553873619675652900730735688169868331170829241535146955750610552731708318729448024042787 : Int) * ((122737884521484375 * 2 ^ 494 : Nat) : Int) = (7442335845147109528362572390056075133354467547159845354072683243523043725662209553873619675652900730735688169868331170829241535146955750610552731708318729448024042787 : Int) * ((122737884521484375 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G024082E0AtanShifted.hi) = q11EdgeS004G024082E0AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((613689422607421875 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt52 : (((613689422607421875 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt53 : (37211679225764115953523348940945622472580908009757729803741872721053290264748684138130848405311930551993379770331978615541997237088212066582377582129162161327602032209 : Int) * ((613689422607421875 * 2 ^ 494 : Nat) : Int) = (37211679225764115953523348940945622472580908009757729803741872721053290264748684138130848405311930551993379770331978615541997237088212066582377582129162161327602032209 : Int) * ((613689422607421875 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G024082E0AtanShifted.lo) = q11EdgeS004G024082E0AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS004G024082E0AtanValue_exact : atanI q11EdgeS004G024082E0AtanArgument = q11EdgeS004G024082E0AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G024082E0AtanArgument q11EdgeS004G024082E0AtanMagnitude q11EdgeS004G024082E0AtanPositive q11EdgeS004G024082E0AtanValue
    q11EdgeS004G024082E0AtanMagnitude_exact q11EdgeS004G024082E0AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G024082E0AtanArgument = N3.frac (11898625880817962885449) (4825266453950000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (4825266453950000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4825266453949999999999 rfl
  have hInt7 : (0 : Int) * 4825266453950000000000 ≤ (11898625880817962885449 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 11898625880817962885449 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS004G024082E0AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G024082E0AtanPositive.lo = N3.frac (7442335845147109528362572390056075133354467547159845354072683243523043725662209553873619675652900730735688169868331170829241535146955750610552731708318729448024042787) (((122737884521484375 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_9e3662c81965837c
  have hBridge10 : q11EdgeS004G024082E0AtanPositive.hi = N3.frac (37211679225764115953523348940945622472580908009757729803741872721053290264748684138130848405311930551993379770331978615541997237088212066582377582129162161327602032209) (((613689422607421875 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_0b152a296a2cd11c
  have hInt11 : 0 < ((122737884521484375 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 122737884521484375 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt12 : (1303504693202 : Int) * ((122737884521484375 * 2 ^ 494 : Nat) : Int) ≤ (7442335845147109528362572390056075133354467547159845354072683243523043725662209553873619675652900730735688169868331170829241535146955750610552731708318729448024042787 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 4727687149896474323278911624351377411881130502210265490048023136618926452094708797131547985134309481522886708705404445374917398970869349498665094025061271518641651712 rfl
  have hInt13 : (7442335845147109528362572390056075133354467547159845354072683243523043725662209553873619675652900730735688169868331170829241535146955750610552731708318729448024042787 : Int) * 1099511627776 < ((1303504693202 : Int)+1) * ((122737884521484375 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1549954075504591304515019054935817956085191075305074933632812811877719528938163629579130068994931404231327760596549185353897514621699436734452806774938728481358348287 rfl
  have hBridge14 : (rdn q11EdgeS004G024082E0AtanPositive.lo) = N3.frac (1303504693202) 1099511627776 := root129_rdn_cert (1303504693202 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((613689422607421875 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 613689422607421875 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt16 : ((1303504693204 : Int)-1) * ((613689422607421875 * 2 ^ 494 : Nat) : Int) < (37211679225764115953523348940945622472580908009757729803741872721053290264748684138130848405311930551993379770331978615541997237088212066582377582129162161327602032209 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 23661420534086757433442137292686583990973977929654996077443421330653040083618263245208725773650667494930194522925088469692996632102671920929274568378027632843171037183 rfl
  have hInt17 : (37211679225764115953523348940945622472580908009757729803741872721053290264748684138130848405311930551993379770331978615541997237088212066582377582129162161327602032209 : Int) * 1099511627776 ≤ (1303504693204 : Int) * ((613689422607421875 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 7726785592918570705527516103749392848857629957921706040960758411830189821546098888344664496995536933840877823584679683951077935860172010236314935621972367156828962816 rfl
  have hBridge18 : (rup q11EdgeS004G024082E0AtanPositive.hi) = N3.frac (1303504693204) 1099511627776 := root129_rup_cert (1303504693204 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS004G024082E0AtanValue.lo = N3.frac (651752346601) (549755813888) := rfl
  have hBridge20 : q11EdgeS004G024082E0AtanValue.hi = N3.frac (325876173301) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1303504693202 : Int) * 549755813888 = (651752346601 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS004G024082E0AtanPositive.lo) = q11EdgeS004G024082E0AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1303504693204 : Int) * 274877906944 = (325876173301 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS004G024082E0AtanPositive.hi) = q11EdgeS004G024082E0AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS004G024082E0 : EV := ⟨⟨((578606933567 : Rat) / 1099511627776), ((144651733393 : Rat) / 274877906944)⟩, ⟨((214305087829 : Rat) / 274877906944), ((857220351317 : Rat) / 1099511627776)⟩, ⟨((651752346601 : Rat) / 549755813888), ((325876173301 : Rat) / 274877906944)⟩⟩
theorem q11EdgeS004G024082E0AtU_exact : edge q11EdgeS004G024082E0U q11EdgeS004G024082Y = q11EdgeS004G024082E0 := by
  refine q11Edge082_exact q11EdgeS004G024082E0U q11EdgeS004G024082Y q11EdgeS004G024082E0LogArgument q11EdgeS004G024082E0AtanArgument q11EdgeS004G024082E0LogValue q11EdgeS004G024082E0AtanValue q11EdgeS004G024082E0
    q11EdgeS004G024082E0LogArgument_exact q11EdgeS004G024082E0AtanArgument_exact q11EdgeS004G024082E0LogValue_exact q11EdgeS004G024082E0AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G024082E0U = N3.frac (11898625880817962885449) (5887976825446319005000) := rfl
  have hBridge5 : q11EdgeS004G024082Y = N3.frac (965053290790000000) (1177595365089263801) := rfl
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
  have hInt17 : 0 < (5887976825446319005000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5887976825446319004999 rfl
  have hInt18 : (0 : Int) * 5887976825446319005000 ≤ (11898625880817962885449 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 11898625880817962885449 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS004G024082E0U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1177595365089263801 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1177595365089263800 rfl
  have hInt22 : (0 : Int) * 1177595365089263801 ≤ (965053290790000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 965053290790000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G024082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G024082E0LogValue.lo = N3.frac (214305087829) (137438953472) := rfl
  have hBridge25 : q11EdgeS004G024082E0LogValue.hi = N3.frac (857220351317) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (214305087829 : Int) * (274877906944 : Int) = (214305087829 : Int) * 2 * 137438953472 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G024082E0LogValue.lo) = N3.frac (214305087829) (274877906944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (857220351317 : Int) * (1099511627776 : Int) = (857220351317 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G024082E0LogValue.hi) = N3.frac (857220351317) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G024082E0AtanValue.lo = N3.frac (651752346601) (549755813888) := rfl
  have hBridge37 : q11EdgeS004G024082E0AtanValue.hi = N3.frac (325876173301) (274877906944) := rfl
  have hInt38 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((214305087829 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-60572819115 : Int) * 274877906944 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G024082E0LogValue.lo) - (1 : Rat)) = N3.frac (-60572819115) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5887976825446319005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (323694949182692361344745734144000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (11898625880817962885449 : Int) * (-60572819115 : Int) * (323694949182692361344745734144000 : Int) = (-144146662639168802820617148511527 : Int) * 5887976825446319005000 * 274877906944 := rfl
  have hBridge47 : (q11EdgeS004G024082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G024082E0LogValue.lo) - (1 : Rat))) = N3.frac (-144146662639168802820617148511527) (323694949182692361344745734144000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1177595365089263801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (5057733580979568146011652096 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (965053290790000000 : Int) * (651752346601 : Int) * (5057733580979568146011652096 : Int) = (4913873022401560321131171875 : Int) * 1177595365089263801 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS004G024082Y * q11EdgeS004G024082E0AtanValue.lo) = N3.frac (4913873022401560321131171875) (5057733580979568146011652096) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (323694949182692361344745734144000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (5057733580979568146011652096 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (323694949182692361344745734144000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-144146662639168802820617148511527 : Int) * 5057733580979568146011652096 + (4913873022401560321131171875 : Int) * 323694949182692361344745734144000) * (323694949182692361344745734144000 : Int) = (170341210794531057731777851488473 : Int) * 323694949182692361344745734144000 * 5057733580979568146011652096 := rfl
  have hBridge57 : ((q11EdgeS004G024082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G024082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS004G024082Y * q11EdgeS004G024082E0AtanValue.lo)) = N3.frac (170341210794531057731777851488473) (323694949182692361344745734144000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((857220351317 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-242291276459 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G024082E0LogValue.hi) - (1 : Rat)) = N3.frac (-242291276459) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5887976825446319005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (6473898983653847226894914682880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (11898625880817962885449 : Int) * (-242291276459 : Int) * (6473898983653847226894914682880000 : Int) = (-2882933252771477430531525007345091 : Int) * 5887976825446319005000 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS004G024082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G024082E0LogValue.hi) - (1 : Rat))) = N3.frac (-2882933252771477430531525007345091) (6473898983653847226894914682880000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1177595365089263801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (2528866790489784073005826048 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (965053290790000000 : Int) * (325876173301 : Int) * (2528866790489784073005826048 : Int) = (2456936511204549899982734375 : Int) * 1177595365089263801 * 274877906944 := rfl
  have hBridge72 : (q11EdgeS004G024082Y * q11EdgeS004G024082E0AtanValue.hi) = N3.frac (2456936511204549899982734375) (2528866790489784073005826048) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (6473898983653847226894914682880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (2528866790489784073005826048 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (6473898983653847226894914682880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-2882933252771477430531525007345091 : Int) * 2528866790489784073005826048 + (2456936511204549899982734375 : Int) * 6473898983653847226894914682880000) * (6473898983653847226894914682880000 : Int) = (3406824215912170313424274992654909 : Int) * 6473898983653847226894914682880000 * 2528866790489784073005826048 := rfl
  have hBridge77 : ((q11EdgeS004G024082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G024082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS004G024082Y * q11EdgeS004G024082E0AtanValue.hi)) = N3.frac (3406824215912170313424274992654909) (6473898983653847226894914682880000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (323694949182692361344745734144000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (578606933567 : Int) * 323694949182692361344745734144000 ≤ (170341210794531057731777851488473 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 306065498456442112150881118978048 rfl
  have hInt80 : (170341210794531057731777851488473 : Int) * 1099511627776 < ((578606933567 : Int)+1) * 323694949182692361344745734144000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 17629450726250249193864615165951 rfl
  have hBridge81 : (rdn ((q11EdgeS004G024082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G024082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS004G024082Y * q11EdgeS004G024082E0AtanValue.lo))) = N3.frac (578606933567) 1099511627776 := root129_rdn_cert (578606933567 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (6473898983653847226894914682880000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((578606933572 : Int)-1) * 6473898983653847226894914682880000 < (3406824215912170313424274992654909 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3919264691500237171788747462672383 rfl
  have hInt84 : (3406824215912170313424274992654909 : Int) * 1099511627776 ≤ (578606933572 : Int) * 6473898983653847226894914682880000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2554634292153610055106167220207616 rfl
  have hBridge85 : (rup ((q11EdgeS004G024082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G024082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS004G024082Y * q11EdgeS004G024082E0AtanValue.hi))) = N3.frac (578606933572) 1099511627776 := root129_rup_cert (578606933572 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G024082E0.g.lo = N3.frac (578606933567) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (578606933567 : Int) * 1099511627776 = (578606933567 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G024082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G024082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS004G024082Y * q11EdgeS004G024082E0AtanValue.lo))) = q11EdgeS004G024082E0.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G024082E0.g.hi = N3.frac (144651733393) (274877906944) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (578606933572 : Int) * 274877906944 = (144651733393 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G024082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G024082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS004G024082Y * q11EdgeS004G024082E0AtanValue.hi))) = q11EdgeS004G024082E0.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G024082E0.l.lo = N3.frac (214305087829) (274877906944) := rfl
  have hInt97 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (214305087829 : Int) * 274877906944 = (214305087829 : Int) * 274877906944 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G024082E0LogValue.lo) = q11EdgeS004G024082E0.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G024082E0.l.hi = N3.frac (857220351317) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (857220351317 : Int) * 1099511627776 = (857220351317 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G024082E0LogValue.hi) = q11EdgeS004G024082E0.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G024082E0.a.lo = N3.frac (651752346601) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (651752346601 : Int) * 549755813888 = (651752346601 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS004G024082E0AtanValue.lo = q11EdgeS004G024082E0.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G024082E0.a.hi = N3.frac (325876173301) (274877906944) := rfl
  have hInt112 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (325876173301 : Int) * 274877906944 = (325876173301 : Int) * 274877906944 := rfl
  have hBridge115 : q11EdgeS004G024082E0AtanValue.hi = q11EdgeS004G024082E0.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G024082E0_exact : edge (q11EdgeS004G024082X) q11EdgeS004G024082Y = q11EdgeS004G024082E0 := by
  rw [q11EdgeS004G024082E0U_exact]
  exact q11EdgeS004G024082E0AtU_exact

end Li2Lean.P0.Q11Data
end
