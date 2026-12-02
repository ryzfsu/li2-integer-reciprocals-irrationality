/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S001G023.Coordinates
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
def q11EdgeS001G023082E2U : Rat := ((125403594043898828369 : Rat) / 313242445333504405000)
def q11EdgeS001G023082E2LogArgument : Rat := ((16942766890823993408056873504170919200161 : Rat) / 98120829558513495592165638154404025000000)
def q11EdgeS001G023082E2AtanArgument : Rat := ((125403594043898828369 : Rat) / 34881305762500000000)
theorem q11EdgeS001G023082E2U_exact : q11EdgeS001G023082X - 2 = q11EdgeS001G023082E2U := by
  have hBridge1 : q11EdgeS001G023082X = N3.frac (751888484710907638369) (313242445333504405000) := rfl
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt3 : (313242445333504405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (313242445333504405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((751888484710907638369 : Int) * 1 - (2 : Int) * 313242445333504405000) * (313242445333504405000 : Int) = (125403594043898828369 : Int) * 313242445333504405000 * 1 := rfl
  have hBridge7 : (q11EdgeS001G023082X - (2 : Rat)) = N3.frac (125403594043898828369) (313242445333504405000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS001G023082E2U = N3.frac (125403594043898828369) (313242445333504405000) := rfl
  have hInt9 : (313242445333504405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (313242445333504405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (125403594043898828369 : Int) * 313242445333504405000 = (125403594043898828369 : Int) * 313242445333504405000 := rfl
  have hBridge12 : (q11EdgeS001G023082X - (2 : Rat)) = q11EdgeS001G023082E2U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS001G023082E2LogArgument_exact : q11EdgeS001G023082E2U ^ 2 + q11EdgeS001G023082Y ^ 2 = q11EdgeS001G023082E2LogArgument := by
  have hBridge1 : q11EdgeS001G023082E2U = N3.frac (125403594043898828369) (313242445333504405000) := rfl
  have hInt2 : (313242445333504405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (313242445333504405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (98120829558513495592165638154404025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (125403594043898828369 : Int) * (125403594043898828369 : Int) * (98120829558513495592165638154404025000000 : Int) = (15726061399126977701650623504170919200161 : Int) * 313242445333504405000 * 313242445333504405000 := rfl
  have hBridge6 : (q11EdgeS001G023082E2U * q11EdgeS001G023082E2U) = N3.frac (15726061399126977701650623504170919200161) (98120829558513495592165638154404025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G023082E2U ^ 2) = (q11EdgeS001G023082E2U * q11EdgeS001G023082E2U) := pow_two q11EdgeS001G023082E2U
  have hBridge8 : (q11EdgeS001G023082E2U ^ 2) = N3.frac (15726061399126977701650623504170919200161) (98120829558513495592165638154404025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G023082Y = N3.frac (6976261152500000) (62648489066700881) := rfl
  have hInt10 : (62648489066700881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (62648489066700881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3924833182340539823686625526176161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (6976261152500000 : Int) * (6976261152500000 : Int) * (3924833182340539823686625526176161 : Int) = (48668219667880628256250000000000 : Int) * 62648489066700881 * 62648489066700881 := rfl
  have hBridge14 : (q11EdgeS001G023082Y * q11EdgeS001G023082Y) = N3.frac (48668219667880628256250000000000) (3924833182340539823686625526176161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS001G023082Y ^ 2) = (q11EdgeS001G023082Y * q11EdgeS001G023082Y) := pow_two q11EdgeS001G023082Y
  have hBridge16 : (q11EdgeS001G023082Y ^ 2) = N3.frac (48668219667880628256250000000000) (3924833182340539823686625526176161) := hBridge15.trans hBridge14
  have hInt17 : (98120829558513495592165638154404025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3924833182340539823686625526176161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (98120829558513495592165638154404025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((15726061399126977701650623504170919200161 : Int) * 3924833182340539823686625526176161 + (48668219667880628256250000000000 : Int) * 98120829558513495592165638154404025000000) * (98120829558513495592165638154404025000000 : Int) = (16942766890823993408056873504170919200161 : Int) * 98120829558513495592165638154404025000000 * 3924833182340539823686625526176161 := rfl
  have hBridge21 : ((q11EdgeS001G023082E2U ^ 2) + (q11EdgeS001G023082Y ^ 2)) = N3.frac (16942766890823993408056873504170919200161) (98120829558513495592165638154404025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G023082E2LogArgument = N3.frac (16942766890823993408056873504170919200161) (98120829558513495592165638154404025000000) := rfl
  have hInt23 : (98120829558513495592165638154404025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (98120829558513495592165638154404025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (16942766890823993408056873504170919200161 : Int) * 98120829558513495592165638154404025000000 = (16942766890823993408056873504170919200161 : Int) * 98120829558513495592165638154404025000000 := rfl
  have hBridge26 : ((q11EdgeS001G023082E2U ^ 2) + (q11EdgeS001G023082Y ^ 2)) = q11EdgeS001G023082E2LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G023082E2AtanArgument_exact : q11EdgeS001G023082E2U / q11EdgeS001G023082Y = q11EdgeS001G023082E2AtanArgument := by
  have hBridge1 : q11EdgeS001G023082E2U = N3.frac (125403594043898828369) (313242445333504405000) := rfl
  have hBridge2 : q11EdgeS001G023082Y = N3.frac (6976261152500000) (62648489066700881) := rfl
  have hInt3 : (313242445333504405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (62648489066700881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (34881305762500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6976261152500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (125403594043898828369 : Int) * 62648489066700881 * (34881305762500000000 : Int) = (125403594043898828369 : Int) * 313242445333504405000 * (6976261152500000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G023082E2U / q11EdgeS001G023082Y) = N3.frac (125403594043898828369) (34881305762500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G023082E2AtanArgument = N3.frac (125403594043898828369) (34881305762500000000) := rfl
  have hInt10 : (34881305762500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (34881305762500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (125403594043898828369 : Int) * 34881305762500000000 = (125403594043898828369 : Int) * 34881305762500000000 := rfl
  have hBridge13 : (q11EdgeS001G023082E2U / q11EdgeS001G023082Y) = q11EdgeS001G023082E2AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G023082E2LogK : Int := -2
def q11EdgeS001G023082E2LogDown : Rat := ((759421594251 : Rat) / 1099511627776)
def q11EdgeS001G023082E2LogUp : Rat := ((189855398563 : Rat) / 274877906944)
def q11EdgeS001G023082E2LogY : Rat := ((-340090033525 : Rat) / 1858933222027)
theorem q11EdgeS001G023082E2LogK_exact : logRed q11EdgeS001G023082E2LogArgument = q11EdgeS001G023082E2LogK := by
  have hBridge1 : q11EdgeS001G023082E2LogArgument = N3.frac (16942766890823993408056873504170919200161) (98120829558513495592165638154404025000000) := rfl
  have hInt2 : (98120829558513495592165638154404025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-42511263853323259492513423246720885510559 : Int) * 16942766890823993408056873504170919200161 + (7340525319057237919896544329910195875776 : Int) * 98120829558513495592165638154404025000000 = 1 := rfl
  have hBridge4 : q11EdgeS001G023082E2LogArgument.num = (16942766890823993408056873504170919200161 : Int) ∧ q11EdgeS001G023082E2LogArgument.den = (98120829558513495592165638154404025000000 : Nat) := N3.canonical hInt2 (-42511263853323259492513423246720885510559) (7340525319057237919896544329910195875776) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 133 ≤ 16942766890823993408056873504170919200161 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (16942766890823993408056873504170919200161 : Nat) < 2 ^ (133 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 16942766890823993408056873504170919200161 = 133 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 136 ≤ 98120829558513495592165638154404025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (98120829558513495592165638154404025000000 : Nat) < 2 ^ (136 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 98120829558513495592165638154404025000000 = 136 := N3.log2 hInt8 hInt9
  have hInt11 : (-3 : Int) < 0 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt12 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge13 : ((2 : Rat) ^ 3) = 8 := by exact_mod_cast hInt12
  have hBridge14 : ((1 : Rat) / 8) = N3.frac (1) (8) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge15 : pow2z (-3 : Int) = ((1 : Rat) / 8) := by rw [root129_pow2z_neg _ hInt11]; change 1 / (2 : Rat) ^ 3 = ((1 : Rat) / 8); rw [hBridge13]
  have hBridge16 : pow2z (-3 : Int) = ((1 : Rat) / 8) := hBridge15
  have hBridge17 : pow2z (-3 : Int) = N3.frac (1) (8) := hBridge16.trans hBridge14
  have hInt18 : (98120829558513495592165638154404025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (12265103694814186949020704769300503125000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (16942766890823993408056873504170919200161 : Int) * 8 * (12265103694814186949020704769300503125000 : Int) = (16942766890823993408056873504170919200161 : Int) * 98120829558513495592165638154404025000000 * (1 : Int) := rfl
  have hBridge23 : (q11EdgeS001G023082E2LogArgument / pow2z (-3 : Int)) = N3.frac (16942766890823993408056873504170919200161) (12265103694814186949020704769300503125000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge17).trans (N3.div hInt18 hInt21 hInt19 hInt20 hInt22)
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
  have hInt41 : 0 < (12265103694814186949020704769300503125000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12265103694814186949020704769300503124999 rfl
  have hInt42 : (4 : Int) * 12265103694814186949020704769300503125000 < (16942766890823993408056873504170919200161 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1767885893215232428087801435310745100482 rfl
  have hBridge43 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS001G023082E2LogArgument / pow2z (-3 : Int)) := by simpa only [hBridge31, hBridge23] using N3.lt hInt40 hInt41 hInt42
  have hInt44 : (133 : Int) - 136 = -3 := rfl
  have he : (Nat.log2 q11EdgeS001G023082E2LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G023082E2LogArgument.den : Int) = -3 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 16942766890823993408056873504170919200161 : Int) - (Nat.log2 98120829558513495592165638154404025000000 : Int)) = -3
    rw [hBridge7, hBridge10]
    exact hInt44
  exact root129_logRed_upper q11EdgeS001G023082E2LogArgument (-3) he hBridge43
theorem q11EdgeS001G023082E2LogDown_exact : rdn (q11EdgeS001G023082E2LogArgument / pow2z q11EdgeS001G023082E2LogK) = q11EdgeS001G023082E2LogDown := by
  have hInt1 : (-2 : Int) < 0 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1 rfl
  have hInt2 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge3 : ((2 : Rat) ^ 2) = 4 := by exact_mod_cast hInt2
  have hBridge4 : ((1 : Rat) / 4) = N3.frac (1) (4) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : pow2z (-2 : Int) = ((1 : Rat) / 4) := by rw [root129_pow2z_neg _ hInt1]; change 1 / (2 : Rat) ^ 2 = ((1 : Rat) / 4); rw [hBridge3]
  have hBridge6 : pow2z (-2 : Int) = ((1 : Rat) / 4) := hBridge5
  have hBridge7 : pow2z (-2 : Int) = N3.frac (1) (4) := hBridge6.trans hBridge4
  have hBridge8 : pow2z q11EdgeS001G023082E2LogK = pow2z (-2 : Int) := by simp only [q11EdgeS001G023082E2LogK]
  have hBridge9 : pow2z q11EdgeS001G023082E2LogK = N3.frac (1) (4) := hBridge8.trans hBridge7
  have hBridge10 : q11EdgeS001G023082E2LogArgument = N3.frac (16942766890823993408056873504170919200161) (98120829558513495592165638154404025000000) := rfl
  have hInt11 : (98120829558513495592165638154404025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (24530207389628373898041409538601006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (16942766890823993408056873504170919200161 : Int) * 4 * (24530207389628373898041409538601006250000 : Int) = (16942766890823993408056873504170919200161 : Int) * 98120829558513495592165638154404025000000 * (1 : Int) := rfl
  have hBridge16 : (q11EdgeS001G023082E2LogArgument / pow2z q11EdgeS001G023082E2LogK) = N3.frac (16942766890823993408056873504170919200161) (24530207389628373898041409538601006250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge9).trans (N3.div hInt11 hInt14 hInt12 hInt13 hInt15)
  have hInt17 : 0 < (24530207389628373898041409538601006250000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt18 : (759421594251 : Int) * 24530207389628373898041409538601006250000 ≤ (16942766890823993408056873504170919200161 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 19966641933984221536718004523378002521936 rfl
  have hInt19 : (16942766890823993408056873504170919200161 : Int) * 1099511627776 < ((759421594251 : Int)+1) * 24530207389628373898041409538601006250000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4563565455644152361323405015223003728063 rfl
  have hBridge20 : (rdn (q11EdgeS001G023082E2LogArgument / pow2z q11EdgeS001G023082E2LogK)) = N3.frac (759421594251) 1099511627776 := root129_rdn_cert (759421594251 : Int) hInt17 hBridge16 hInt18 hInt19
  have hBridge21 : q11EdgeS001G023082E2LogDown = N3.frac (759421594251) (1099511627776) := rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (759421594251 : Int) * 1099511627776 = (759421594251 : Int) * 1099511627776 := rfl
  have hBridge25 : (rdn (q11EdgeS001G023082E2LogArgument / pow2z q11EdgeS001G023082E2LogK)) = q11EdgeS001G023082E2LogDown := by simpa only [hBridge20, hBridge21] using N3.eq hInt22 hInt23 hInt24
  exact hBridge25
theorem q11EdgeS001G023082E2LogUp_exact : rup (q11EdgeS001G023082E2LogArgument / pow2z q11EdgeS001G023082E2LogK) = q11EdgeS001G023082E2LogUp := by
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
  have hBridge15 : pow2z q11EdgeS001G023082E2LogK = pow2z (-2 : Int) := by simp only [q11EdgeS001G023082E2LogK]
  have hBridge16 : pow2z q11EdgeS001G023082E2LogK = N3.frac (1) (4) := hBridge15.trans hBridge14
  have hBridge17 : q11EdgeS001G023082E2LogArgument = N3.frac (16942766890823993408056873504170919200161) (98120829558513495592165638154404025000000) := rfl
  have hInt18 : (98120829558513495592165638154404025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (24530207389628373898041409538601006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (16942766890823993408056873504170919200161 : Int) * 4 * (24530207389628373898041409538601006250000 : Int) = (16942766890823993408056873504170919200161 : Int) * 98120829558513495592165638154404025000000 * (1 : Int) := rfl
  have hBridge23 : (q11EdgeS001G023082E2LogArgument / pow2z q11EdgeS001G023082E2LogK) = N3.frac (16942766890823993408056873504170919200161) (24530207389628373898041409538601006250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge17 hBridge16).trans (N3.div hInt18 hInt21 hInt19 hInt20 hInt22)
  have hInt24 : 0 < (24530207389628373898041409538601006250000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt25 : ((759421594252 : Int)-1) * 24530207389628373898041409538601006250000 < (16942766890823993408056873504170919200161 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 19966641933984221536718004523378002521935 rfl
  have hInt26 : (16942766890823993408056873504170919200161 : Int) * 1099511627776 ≤ (759421594252 : Int) * 24530207389628373898041409538601006250000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4563565455644152361323405015223003728064 rfl
  have hBridge27 : (rup (q11EdgeS001G023082E2LogArgument / pow2z q11EdgeS001G023082E2LogK)) = N3.frac (759421594252) 1099511627776 := root129_rup_cert (759421594252 : Int) hInt24 hBridge23 hInt25 hInt26
  have hBridge28 : q11EdgeS001G023082E2LogUp = N3.frac (189855398563) (274877906944) := rfl
  have hInt29 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (759421594252 : Int) * 274877906944 = (189855398563 : Int) * 1099511627776 := rfl
  have hBridge32 : (rup (q11EdgeS001G023082E2LogArgument / pow2z q11EdgeS001G023082E2LogK)) = q11EdgeS001G023082E2LogUp := by simpa only [hBridge27, hBridge28] using N3.eq hInt29 hInt30 hInt31
  exact hBridge32
theorem q11EdgeS001G023082E2LogY_exact : logCoordinate q11EdgeS001G023082E2LogDown = q11EdgeS001G023082E2LogY := by
  have hBridge1 : q11EdgeS001G023082E2LogDown = N3.frac (759421594251) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((759421594251 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-340090033525 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS001G023082E2LogDown - (1 : Rat)) = N3.frac (-340090033525) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((759421594251 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1858933222027 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS001G023082E2LogDown + (1 : Rat)) = N3.frac (1858933222027) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1858933222027 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1858933222027 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-340090033525 : Int) * 1099511627776 * (1858933222027 : Int) = (-340090033525 : Int) * 1099511627776 * (1858933222027 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G023082E2LogDown - (1 : Rat)) / (q11EdgeS001G023082E2LogDown + (1 : Rat))) = N3.frac (-340090033525) (1858933222027) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G023082E2LogDown = ((q11EdgeS001G023082E2LogDown - (1 : Rat)) / (q11EdgeS001G023082E2LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G023082E2LogDown = N3.frac (-340090033525) (1858933222027) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G023082E2LogY = N3.frac (-340090033525) (1858933222027) := rfl
  have hInt23 : (1858933222027 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1858933222027 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-340090033525 : Int) * 1858933222027 = (-340090033525 : Int) * 1858933222027 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G023082E2LogDown = q11EdgeS001G023082E2LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G023082E2LogH0 : Rat := ((4485361811855356161216862693214815345346779085608310477832864874863836281816606087681158622923769284009511527406081091288716 : Rat) / 4434864952081484111800675892739532365012864696901269533319168734273986068680586336732275904627501333628161397392138239111841)
def q11EdgeS001G023082E2LogH1 : Rat := ((436592792412921812418500779132663900461624522058046882089524156270425099842801838521765028257325443 : Rat) / 1283372773193578101119411775407053818743763078545456174176096098163916989405411380731687448942580329)
def q11EdgeS001G023082E2LogH2 : Rat := ((380502089868016143045652182166196856959973622950950412961540887332122359776 : Rat) / 1856928782241206360176503961150108513957042984673641363230107111887989502005)
def q11EdgeS001G023082E2LogH3 : Rat := ((15763853364862651411017075384762944226625938123067 : Rat) / 107472577705860404798127223267789787962775859318969)
def q11EdgeS001G023082E2LogH4 : Rat := ((3550264640149076461200604 : Rat) / 31100694515601153101898561)
def q11EdgeS001G023082E2LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G023082E2LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G023082E2LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G023082E2LogP1 : Rat := ((115661230903035623925625 : Rat) / 3455632723955683677988729)
def q11EdgeS001G023082E2LogP2 : Rat := ((13377520334005322809583770116242826935531640625 : Rat) / 11941397522873378310903024807532198662530651035441)
def q11EdgeS001G023082E2LogP3 : Rat := ((1547260468261443884099746667514155485271821113461731360210459228515625 : Rat) / 41265084049804585781700088025557966976823177437192030294002380264177544489)
def q11EdgeS001G023082E2LogP4 : Rat := ((178958050286725883542881817945141787098432983402049881645712456909272812552263110504150390625 : Rat) / 142596974799286455679934641711894868749307008727272908241788455351546332156156820081298605438064481)
def q11EdgeS001G023082E2LogP5 : Rat := ((20698508376170062960593350980193547258046566204089332005703331602983127407592612331276739457389802494144439697265625 : Rat) / 492762772453498234644519543637725818334762744100141059257685414919331785408954037414697322736389037069795710821348693234649)
def q11EdgeS001G023082E2LogP6 : Rat := ((2394014956644622597004176479451946993884754354233078025507922266383235730263476313163662069456121736380527902439683711867392063140869140625 : Rat) / 1702807161637436834214616355250809876543464436799107720127284305976523380171365210563574529644441087050610339100476618124499054433542652237574271121)
theorem q11EdgeS001G023082E2LogH6_exact : hsum (q11EdgeS001G023082E2LogY ^ 2) 6 0 = q11EdgeS001G023082E2LogH6 := by
  have hBridge1 : q11EdgeS001G023082E2LogY = N3.frac (-340090033525) (1858933222027) := rfl
  have hInt2 : (1858933222027 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1858933222027 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3455632723955683677988729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-340090033525 : Int) * (-340090033525 : Int) * (3455632723955683677988729 : Int) = (115661230903035623925625 : Int) * 1858933222027 * 1858933222027 := rfl
  have hBridge6 : (q11EdgeS001G023082E2LogY * q11EdgeS001G023082E2LogY) = N3.frac (115661230903035623925625) (3455632723955683677988729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G023082E2LogY ^ 2) = (q11EdgeS001G023082E2LogY * q11EdgeS001G023082E2LogY) := pow_two q11EdgeS001G023082E2LogY
  have hBridge8 : (q11EdgeS001G023082E2LogY ^ 2) = N3.frac (115661230903035623925625) (3455632723955683677988729) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G023082E2LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G023082E2LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G023082E2LogH5_exact : hsum (q11EdgeS001G023082E2LogY ^ 2) 5 1 = q11EdgeS001G023082E2LogH5 := by
  have hBridge1 : q11EdgeS001G023082E2LogY = N3.frac (-340090033525) (1858933222027) := rfl
  have hInt2 : (1858933222027 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1858933222027 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3455632723955683677988729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-340090033525 : Int) * (-340090033525 : Int) * (3455632723955683677988729 : Int) = (115661230903035623925625 : Int) * 1858933222027 * 1858933222027 := rfl
  have hBridge6 : (q11EdgeS001G023082E2LogY * q11EdgeS001G023082E2LogY) = N3.frac (115661230903035623925625) (3455632723955683677988729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G023082E2LogY ^ 2) = (q11EdgeS001G023082E2LogY * q11EdgeS001G023082E2LogY) := pow_two q11EdgeS001G023082E2LogY
  have hBridge8 : (q11EdgeS001G023082E2LogY ^ 2) = N3.frac (115661230903035623925625) (3455632723955683677988729) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G023082E2LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G023082E2LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3455632723955683677988729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (115661230903035623925625 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3455632723955683677988729 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G023082E2LogY ^ 2) * q11EdgeS001G023082E2LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G023082E2LogY ^ 2) * q11EdgeS001G023082E2LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G023082E2LogY ^ 2) * q11EdgeS001G023082E2LogH6)) = q11EdgeS001G023082E2LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G023082E2LogY ^ 2) 5 0 q11EdgeS001G023082E2LogH6 q11EdgeS001G023082E2LogH5 q11EdgeS001G023082E2LogH6_exact hBridge32
theorem q11EdgeS001G023082E2LogH4_exact : hsum (q11EdgeS001G023082E2LogY ^ 2) 4 2 = q11EdgeS001G023082E2LogH4 := by
  have hBridge1 : q11EdgeS001G023082E2LogY = N3.frac (-340090033525) (1858933222027) := rfl
  have hInt2 : (1858933222027 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1858933222027 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3455632723955683677988729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-340090033525 : Int) * (-340090033525 : Int) * (3455632723955683677988729 : Int) = (115661230903035623925625 : Int) * 1858933222027 * 1858933222027 := rfl
  have hBridge6 : (q11EdgeS001G023082E2LogY * q11EdgeS001G023082E2LogY) = N3.frac (115661230903035623925625) (3455632723955683677988729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G023082E2LogY ^ 2) = (q11EdgeS001G023082E2LogY * q11EdgeS001G023082E2LogY) := pow_two q11EdgeS001G023082E2LogY
  have hBridge8 : (q11EdgeS001G023082E2LogY ^ 2) = N3.frac (115661230903035623925625) (3455632723955683677988729) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G023082E2LogH4 = N3.frac (3550264640149076461200604) (31100694515601153101898561) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G023082E2LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3455632723955683677988729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3455632723955683677988729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (115661230903035623925625 : Int) * (1 : Int) * (3455632723955683677988729 : Int) = (10514657354821420356875 : Int) * 3455632723955683677988729 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G023082E2LogY ^ 2) * q11EdgeS001G023082E2LogH5) = N3.frac (10514657354821420356875) (3455632723955683677988729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3455632723955683677988729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (31100694515601153101898561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3455632723955683677988729 + (10514657354821420356875 : Int) * 9) * (31100694515601153101898561 : Int) = (3550264640149076461200604 : Int) * 9 * 3455632723955683677988729 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G023082E2LogY ^ 2) * q11EdgeS001G023082E2LogH5)) = N3.frac (3550264640149076461200604) (31100694515601153101898561) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (31100694515601153101898561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (31100694515601153101898561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3550264640149076461200604 : Int) * 31100694515601153101898561 = (3550264640149076461200604 : Int) * 31100694515601153101898561 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G023082E2LogY ^ 2) * q11EdgeS001G023082E2LogH5)) = q11EdgeS001G023082E2LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G023082E2LogY ^ 2) 4 1 q11EdgeS001G023082E2LogH5 q11EdgeS001G023082E2LogH4 q11EdgeS001G023082E2LogH5_exact hBridge32
theorem q11EdgeS001G023082E2LogH3_exact : hsum (q11EdgeS001G023082E2LogY ^ 2) 3 3 = q11EdgeS001G023082E2LogH3 := by
  have hBridge1 : q11EdgeS001G023082E2LogY = N3.frac (-340090033525) (1858933222027) := rfl
  have hInt2 : (1858933222027 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1858933222027 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3455632723955683677988729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-340090033525 : Int) * (-340090033525 : Int) * (3455632723955683677988729 : Int) = (115661230903035623925625 : Int) * 1858933222027 * 1858933222027 := rfl
  have hBridge6 : (q11EdgeS001G023082E2LogY * q11EdgeS001G023082E2LogY) = N3.frac (115661230903035623925625) (3455632723955683677988729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G023082E2LogY ^ 2) = (q11EdgeS001G023082E2LogY * q11EdgeS001G023082E2LogY) := pow_two q11EdgeS001G023082E2LogY
  have hBridge8 : (q11EdgeS001G023082E2LogY ^ 2) = N3.frac (115661230903035623925625) (3455632723955683677988729) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G023082E2LogH3 = N3.frac (15763853364862651411017075384762944226625938123067) (107472577705860404798127223267789787962775859318969) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G023082E2LogH4 = N3.frac (3550264640149076461200604) (31100694515601153101898561) := rfl
  have hInt19 : (3455632723955683677988729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (31100694515601153101898561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (107472577705860404798127223267789787962775859318969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (115661230903035623925625 : Int) * (3550264640149076461200604 : Int) * (107472577705860404798127223267789787962775859318969 : Int) = (410627978311165011284614917935831660515101077500 : Int) * 3455632723955683677988729 * 31100694515601153101898561 := rfl
  have hBridge23 : ((q11EdgeS001G023082E2LogY ^ 2) * q11EdgeS001G023082E2LogH4) = N3.frac (410627978311165011284614917935831660515101077500) (107472577705860404798127223267789787962775859318969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (107472577705860404798127223267789787962775859318969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (107472577705860404798127223267789787962775859318969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 107472577705860404798127223267789787962775859318969 + (410627978311165011284614917935831660515101077500 : Int) * 7) * (107472577705860404798127223267789787962775859318969 : Int) = (15763853364862651411017075384762944226625938123067 : Int) * 7 * 107472577705860404798127223267789787962775859318969 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G023082E2LogY ^ 2) * q11EdgeS001G023082E2LogH4)) = N3.frac (15763853364862651411017075384762944226625938123067) (107472577705860404798127223267789787962775859318969) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (107472577705860404798127223267789787962775859318969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (107472577705860404798127223267789787962775859318969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (15763853364862651411017075384762944226625938123067 : Int) * 107472577705860404798127223267789787962775859318969 = (15763853364862651411017075384762944226625938123067 : Int) * 107472577705860404798127223267789787962775859318969 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G023082E2LogY ^ 2) * q11EdgeS001G023082E2LogH4)) = q11EdgeS001G023082E2LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G023082E2LogY ^ 2) 3 2 q11EdgeS001G023082E2LogH4 q11EdgeS001G023082E2LogH3 q11EdgeS001G023082E2LogH4_exact hBridge32
theorem q11EdgeS001G023082E2LogH2_exact : hsum (q11EdgeS001G023082E2LogY ^ 2) 2 4 = q11EdgeS001G023082E2LogH2 := by
  have hBridge1 : q11EdgeS001G023082E2LogY = N3.frac (-340090033525) (1858933222027) := rfl
  have hInt2 : (1858933222027 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1858933222027 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3455632723955683677988729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-340090033525 : Int) * (-340090033525 : Int) * (3455632723955683677988729 : Int) = (115661230903035623925625 : Int) * 1858933222027 * 1858933222027 := rfl
  have hBridge6 : (q11EdgeS001G023082E2LogY * q11EdgeS001G023082E2LogY) = N3.frac (115661230903035623925625) (3455632723955683677988729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G023082E2LogY ^ 2) = (q11EdgeS001G023082E2LogY * q11EdgeS001G023082E2LogY) := pow_two q11EdgeS001G023082E2LogY
  have hBridge8 : (q11EdgeS001G023082E2LogY ^ 2) = N3.frac (115661230903035623925625) (3455632723955683677988729) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G023082E2LogH2 = N3.frac (380502089868016143045652182166196856959973622950950412961540887332122359776) (1856928782241206360176503961150108513957042984673641363230107111887989502005) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G023082E2LogH3 = N3.frac (15763853364862651411017075384762944226625938123067) (107472577705860404798127223267789787962775859318969) := rfl
  have hInt19 : (3455632723955683677988729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (107472577705860404798127223267789787962775859318969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (371385756448241272035300792230021702791408596934728272646021422377597900401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (115661230903035623925625 : Int) * (15763853364862651411017075384762944226625938123067 : Int) * (371385756448241272035300792230021702791408596934728272646021422377597900401 : Int) = (1823266683954974202070277987235030833713005203244428063103892990904891875 : Int) * 3455632723955683677988729 * 107472577705860404798127223267789787962775859318969 := rfl
  have hBridge23 : ((q11EdgeS001G023082E2LogY ^ 2) * q11EdgeS001G023082E2LogH3) = N3.frac (1823266683954974202070277987235030833713005203244428063103892990904891875) (371385756448241272035300792230021702791408596934728272646021422377597900401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (371385756448241272035300792230021702791408596934728272646021422377597900401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1856928782241206360176503961150108513957042984673641363230107111887989502005 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 371385756448241272035300792230021702791408596934728272646021422377597900401 + (1823266683954974202070277987235030833713005203244428063103892990904891875 : Int) * 5) * (1856928782241206360176503961150108513957042984673641363230107111887989502005 : Int) = (380502089868016143045652182166196856959973622950950412961540887332122359776 : Int) * 5 * 371385756448241272035300792230021702791408596934728272646021422377597900401 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G023082E2LogY ^ 2) * q11EdgeS001G023082E2LogH3)) = N3.frac (380502089868016143045652182166196856959973622950950412961540887332122359776) (1856928782241206360176503961150108513957042984673641363230107111887989502005) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1856928782241206360176503961150108513957042984673641363230107111887989502005 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1856928782241206360176503961150108513957042984673641363230107111887989502005 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (380502089868016143045652182166196856959973622950950412961540887332122359776 : Int) * 1856928782241206360176503961150108513957042984673641363230107111887989502005 = (380502089868016143045652182166196856959973622950950412961540887332122359776 : Int) * 1856928782241206360176503961150108513957042984673641363230107111887989502005 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G023082E2LogY ^ 2) * q11EdgeS001G023082E2LogH3)) = q11EdgeS001G023082E2LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G023082E2LogY ^ 2) 2 3 q11EdgeS001G023082E2LogH3 q11EdgeS001G023082E2LogH2 q11EdgeS001G023082E2LogH3_exact hBridge32
theorem q11EdgeS001G023082E2LogH1_exact : hsum (q11EdgeS001G023082E2LogY ^ 2) 1 5 = q11EdgeS001G023082E2LogH1 := by
  have hBridge1 : q11EdgeS001G023082E2LogY = N3.frac (-340090033525) (1858933222027) := rfl
  have hInt2 : (1858933222027 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1858933222027 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3455632723955683677988729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-340090033525 : Int) * (-340090033525 : Int) * (3455632723955683677988729 : Int) = (115661230903035623925625 : Int) * 1858933222027 * 1858933222027 := rfl
  have hBridge6 : (q11EdgeS001G023082E2LogY * q11EdgeS001G023082E2LogY) = N3.frac (115661230903035623925625) (3455632723955683677988729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G023082E2LogY ^ 2) = (q11EdgeS001G023082E2LogY * q11EdgeS001G023082E2LogY) := pow_two q11EdgeS001G023082E2LogY
  have hBridge8 : (q11EdgeS001G023082E2LogY ^ 2) = N3.frac (115661230903035623925625) (3455632723955683677988729) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G023082E2LogH1 = N3.frac (436592792412921812418500779132663900461624522058046882089524156270425099842801838521765028257325443) (1283372773193578101119411775407053818743763078545456174176096098163916989405411380731687448942580329) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G023082E2LogH2 = N3.frac (380502089868016143045652182166196856959973622950950412961540887332122359776) (1856928782241206360176503961150108513957042984673641363230107111887989502005) := rfl
  have hInt19 : (3455632723955683677988729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1856928782241206360176503961150108513957042984673641363230107111887989502005 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1283372773193578101119411775407053818743763078545456174176096098163916989405411380731687448942580329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (115661230903035623925625 : Int) * (380502089868016143045652182166196856959973622950950412961540887332122359776 : Int) * (1283372773193578101119411775407053818743763078545456174176096098163916989405411380731687448942580329 : Int) = (8801868015062445378696853996979294213703495876228157364158790215786103374331378277869211943132000 : Int) * 3455632723955683677988729 * 1856928782241206360176503961150108513957042984673641363230107111887989502005 := rfl
  have hBridge23 : ((q11EdgeS001G023082E2LogY ^ 2) * q11EdgeS001G023082E2LogH2) = N3.frac (8801868015062445378696853996979294213703495876228157364158790215786103374331378277869211943132000) (1283372773193578101119411775407053818743763078545456174176096098163916989405411380731687448942580329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1283372773193578101119411775407053818743763078545456174176096098163916989405411380731687448942580329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1283372773193578101119411775407053818743763078545456174176096098163916989405411380731687448942580329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1283372773193578101119411775407053818743763078545456174176096098163916989405411380731687448942580329 + (8801868015062445378696853996979294213703495876228157364158790215786103374331378277869211943132000 : Int) * 3) * (1283372773193578101119411775407053818743763078545456174176096098163916989405411380731687448942580329 : Int) = (436592792412921812418500779132663900461624522058046882089524156270425099842801838521765028257325443 : Int) * 3 * 1283372773193578101119411775407053818743763078545456174176096098163916989405411380731687448942580329 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G023082E2LogY ^ 2) * q11EdgeS001G023082E2LogH2)) = N3.frac (436592792412921812418500779132663900461624522058046882089524156270425099842801838521765028257325443) (1283372773193578101119411775407053818743763078545456174176096098163916989405411380731687448942580329) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1283372773193578101119411775407053818743763078545456174176096098163916989405411380731687448942580329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1283372773193578101119411775407053818743763078545456174176096098163916989405411380731687448942580329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (436592792412921812418500779132663900461624522058046882089524156270425099842801838521765028257325443 : Int) * 1283372773193578101119411775407053818743763078545456174176096098163916989405411380731687448942580329 = (436592792412921812418500779132663900461624522058046882089524156270425099842801838521765028257325443 : Int) * 1283372773193578101119411775407053818743763078545456174176096098163916989405411380731687448942580329 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G023082E2LogY ^ 2) * q11EdgeS001G023082E2LogH2)) = q11EdgeS001G023082E2LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G023082E2LogY ^ 2) 1 4 q11EdgeS001G023082E2LogH2 q11EdgeS001G023082E2LogH1 q11EdgeS001G023082E2LogH2_exact hBridge32
theorem q11EdgeS001G023082E2LogH0_exact : hsum (q11EdgeS001G023082E2LogY ^ 2) 0 6 = q11EdgeS001G023082E2LogH0 := by
  have hBridge1 : q11EdgeS001G023082E2LogY = N3.frac (-340090033525) (1858933222027) := rfl
  have hInt2 : (1858933222027 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1858933222027 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3455632723955683677988729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-340090033525 : Int) * (-340090033525 : Int) * (3455632723955683677988729 : Int) = (115661230903035623925625 : Int) * 1858933222027 * 1858933222027 := rfl
  have hBridge6 : (q11EdgeS001G023082E2LogY * q11EdgeS001G023082E2LogY) = N3.frac (115661230903035623925625) (3455632723955683677988729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G023082E2LogY ^ 2) = (q11EdgeS001G023082E2LogY * q11EdgeS001G023082E2LogY) := pow_two q11EdgeS001G023082E2LogY
  have hBridge8 : (q11EdgeS001G023082E2LogY ^ 2) = N3.frac (115661230903035623925625) (3455632723955683677988729) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G023082E2LogH0 = N3.frac (4485361811855356161216862693214815345346779085608310477832864874863836281816606087681158622923769284009511527406081091288716) (4434864952081484111800675892739532365012864696901269533319168734273986068680586336732275904627501333628161397392138239111841) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G023082E2LogH1 = N3.frac (436592792412921812418500779132663900461624522058046882089524156270425099842801838521765028257325443) (1283372773193578101119411775407053818743763078545456174176096098163916989405411380731687448942580329) := rfl
  have hInt19 : (3455632723955683677988729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1283372773193578101119411775407053818743763078545456174176096098163916989405411380731687448942580329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4434864952081484111800675892739532365012864696901269533319168734273986068680586336732275904627501333628161397392138239111841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (115661230903035623925625 : Int) * (436592792412921812418500779132663900461624522058046882089524156270425099842801838521765028257325443 : Int) * (4434864952081484111800675892739532365012864696901269533319168734273986068680586336732275904627501333628161397392138239111841 : Int) = (50496859773872049416186800475282980333914388707040944513696140589850213136019750948882718296267950381350130013942852176875 : Int) * 3455632723955683677988729 * 1283372773193578101119411775407053818743763078545456174176096098163916989405411380731687448942580329 := rfl
  have hBridge23 : ((q11EdgeS001G023082E2LogY ^ 2) * q11EdgeS001G023082E2LogH1) = N3.frac (50496859773872049416186800475282980333914388707040944513696140589850213136019750948882718296267950381350130013942852176875) (4434864952081484111800675892739532365012864696901269533319168734273986068680586336732275904627501333628161397392138239111841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4434864952081484111800675892739532365012864696901269533319168734273986068680586336732275904627501333628161397392138239111841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (4434864952081484111800675892739532365012864696901269533319168734273986068680586336732275904627501333628161397392138239111841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 4434864952081484111800675892739532365012864696901269533319168734273986068680586336732275904627501333628161397392138239111841 + (50496859773872049416186800475282980333914388707040944513696140589850213136019750948882718296267950381350130013942852176875 : Int) * 1) * (4434864952081484111800675892739532365012864696901269533319168734273986068680586336732275904627501333628161397392138239111841 : Int) = (4485361811855356161216862693214815345346779085608310477832864874863836281816606087681158622923769284009511527406081091288716 : Int) * 1 * 4434864952081484111800675892739532365012864696901269533319168734273986068680586336732275904627501333628161397392138239111841 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G023082E2LogY ^ 2) * q11EdgeS001G023082E2LogH1)) = N3.frac (4485361811855356161216862693214815345346779085608310477832864874863836281816606087681158622923769284009511527406081091288716) (4434864952081484111800675892739532365012864696901269533319168734273986068680586336732275904627501333628161397392138239111841) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (4434864952081484111800675892739532365012864696901269533319168734273986068680586336732275904627501333628161397392138239111841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4434864952081484111800675892739532365012864696901269533319168734273986068680586336732275904627501333628161397392138239111841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (4485361811855356161216862693214815345346779085608310477832864874863836281816606087681158622923769284009511527406081091288716 : Int) * 4434864952081484111800675892739532365012864696901269533319168734273986068680586336732275904627501333628161397392138239111841 = (4485361811855356161216862693214815345346779085608310477832864874863836281816606087681158622923769284009511527406081091288716 : Int) * 4434864952081484111800675892739532365012864696901269533319168734273986068680586336732275904627501333628161397392138239111841 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G023082E2LogY ^ 2) * q11EdgeS001G023082E2LogH1)) = q11EdgeS001G023082E2LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G023082E2LogY ^ 2) 0 5 q11EdgeS001G023082E2LogH1 q11EdgeS001G023082E2LogH0 q11EdgeS001G023082E2LogH1_exact hBridge32
theorem q11EdgeS001G023082E2LogP0_exact : (q11EdgeS001G023082E2LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G023082E2LogP0 := by
  have hBridge1 : q11EdgeS001G023082E2LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G023082E2LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G023082E2LogP1_exact : (q11EdgeS001G023082E2LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G023082E2LogP1 := by
  have hBridge1 : q11EdgeS001G023082E2LogP1 = N3.frac (115661230903035623925625) (3455632723955683677988729) := rfl
  have hBridge2 : q11EdgeS001G023082E2LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G023082E2LogY = N3.frac (-340090033525) (1858933222027) := rfl
  have hInt4 : (1858933222027 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1858933222027 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3455632723955683677988729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-340090033525 : Int) * (-340090033525 : Int) * (3455632723955683677988729 : Int) = (115661230903035623925625 : Int) * 1858933222027 * 1858933222027 := rfl
  have hBridge8 : (q11EdgeS001G023082E2LogY * q11EdgeS001G023082E2LogY) = N3.frac (115661230903035623925625) (3455632723955683677988729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G023082E2LogY ^ 2) = (q11EdgeS001G023082E2LogY * q11EdgeS001G023082E2LogY) := pow_two q11EdgeS001G023082E2LogY
  have hBridge10 : (q11EdgeS001G023082E2LogY ^ 2) = N3.frac (115661230903035623925625) (3455632723955683677988729) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3455632723955683677988729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3455632723955683677988729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (115661230903035623925625 : Int) * (3455632723955683677988729 : Int) = (115661230903035623925625 : Int) * 1 * 3455632723955683677988729 := rfl
  have hBridge15 : (q11EdgeS001G023082E2LogP0 * (q11EdgeS001G023082E2LogY ^ 2)) = N3.frac (115661230903035623925625) (3455632723955683677988729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3455632723955683677988729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3455632723955683677988729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (115661230903035623925625 : Int) * 3455632723955683677988729 = (115661230903035623925625 : Int) * 3455632723955683677988729 := rfl
  have hBridge19 : (q11EdgeS001G023082E2LogP0 * (q11EdgeS001G023082E2LogY ^ 2)) = q11EdgeS001G023082E2LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G023082E2LogY ^ 2) 0 q11EdgeS001G023082E2LogP0 q11EdgeS001G023082E2LogP1 q11EdgeS001G023082E2LogP0_exact hBridge19
theorem q11EdgeS001G023082E2LogP2_exact : (q11EdgeS001G023082E2LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G023082E2LogP2 := by
  have hBridge1 : q11EdgeS001G023082E2LogP2 = N3.frac (13377520334005322809583770116242826935531640625) (11941397522873378310903024807532198662530651035441) := rfl
  have hBridge2 : q11EdgeS001G023082E2LogP1 = N3.frac (115661230903035623925625) (3455632723955683677988729) := rfl
  have hBridge3 : q11EdgeS001G023082E2LogY = N3.frac (-340090033525) (1858933222027) := rfl
  have hInt4 : (1858933222027 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1858933222027 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3455632723955683677988729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-340090033525 : Int) * (-340090033525 : Int) * (3455632723955683677988729 : Int) = (115661230903035623925625 : Int) * 1858933222027 * 1858933222027 := rfl
  have hBridge8 : (q11EdgeS001G023082E2LogY * q11EdgeS001G023082E2LogY) = N3.frac (115661230903035623925625) (3455632723955683677988729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G023082E2LogY ^ 2) = (q11EdgeS001G023082E2LogY * q11EdgeS001G023082E2LogY) := pow_two q11EdgeS001G023082E2LogY
  have hBridge10 : (q11EdgeS001G023082E2LogY ^ 2) = N3.frac (115661230903035623925625) (3455632723955683677988729) := hBridge9.trans hBridge8
  have hInt11 : (3455632723955683677988729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3455632723955683677988729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (11941397522873378310903024807532198662530651035441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (115661230903035623925625 : Int) * (115661230903035623925625 : Int) * (11941397522873378310903024807532198662530651035441 : Int) = (13377520334005322809583770116242826935531640625 : Int) * 3455632723955683677988729 * 3455632723955683677988729 := rfl
  have hBridge15 : (q11EdgeS001G023082E2LogP1 * (q11EdgeS001G023082E2LogY ^ 2)) = N3.frac (13377520334005322809583770116242826935531640625) (11941397522873378310903024807532198662530651035441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (11941397522873378310903024807532198662530651035441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (11941397522873378310903024807532198662530651035441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (13377520334005322809583770116242826935531640625 : Int) * 11941397522873378310903024807532198662530651035441 = (13377520334005322809583770116242826935531640625 : Int) * 11941397522873378310903024807532198662530651035441 := rfl
  have hBridge19 : (q11EdgeS001G023082E2LogP1 * (q11EdgeS001G023082E2LogY ^ 2)) = q11EdgeS001G023082E2LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G023082E2LogY ^ 2) 1 q11EdgeS001G023082E2LogP1 q11EdgeS001G023082E2LogP2 q11EdgeS001G023082E2LogP1_exact hBridge19
theorem q11EdgeS001G023082E2LogP3_exact : (q11EdgeS001G023082E2LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G023082E2LogP3 := by
  have hBridge1 : q11EdgeS001G023082E2LogP3 = N3.frac (1547260468261443884099746667514155485271821113461731360210459228515625) (41265084049804585781700088025557966976823177437192030294002380264177544489) := rfl
  have hBridge2 : q11EdgeS001G023082E2LogP2 = N3.frac (13377520334005322809583770116242826935531640625) (11941397522873378310903024807532198662530651035441) := rfl
  have hBridge3 : q11EdgeS001G023082E2LogY = N3.frac (-340090033525) (1858933222027) := rfl
  have hInt4 : (1858933222027 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1858933222027 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3455632723955683677988729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-340090033525 : Int) * (-340090033525 : Int) * (3455632723955683677988729 : Int) = (115661230903035623925625 : Int) * 1858933222027 * 1858933222027 := rfl
  have hBridge8 : (q11EdgeS001G023082E2LogY * q11EdgeS001G023082E2LogY) = N3.frac (115661230903035623925625) (3455632723955683677988729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G023082E2LogY ^ 2) = (q11EdgeS001G023082E2LogY * q11EdgeS001G023082E2LogY) := pow_two q11EdgeS001G023082E2LogY
  have hBridge10 : (q11EdgeS001G023082E2LogY ^ 2) = N3.frac (115661230903035623925625) (3455632723955683677988729) := hBridge9.trans hBridge8
  have hInt11 : (11941397522873378310903024807532198662530651035441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3455632723955683677988729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (41265084049804585781700088025557966976823177437192030294002380264177544489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (13377520334005322809583770116242826935531640625 : Int) * (115661230903035623925625 : Int) * (41265084049804585781700088025557966976823177437192030294002380264177544489 : Int) = (1547260468261443884099746667514155485271821113461731360210459228515625 : Int) * 11941397522873378310903024807532198662530651035441 * 3455632723955683677988729 := rfl
  have hBridge15 : (q11EdgeS001G023082E2LogP2 * (q11EdgeS001G023082E2LogY ^ 2)) = N3.frac (1547260468261443884099746667514155485271821113461731360210459228515625) (41265084049804585781700088025557966976823177437192030294002380264177544489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (41265084049804585781700088025557966976823177437192030294002380264177544489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (41265084049804585781700088025557966976823177437192030294002380264177544489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1547260468261443884099746667514155485271821113461731360210459228515625 : Int) * 41265084049804585781700088025557966976823177437192030294002380264177544489 = (1547260468261443884099746667514155485271821113461731360210459228515625 : Int) * 41265084049804585781700088025557966976823177437192030294002380264177544489 := rfl
  have hBridge19 : (q11EdgeS001G023082E2LogP2 * (q11EdgeS001G023082E2LogY ^ 2)) = q11EdgeS001G023082E2LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G023082E2LogY ^ 2) 2 q11EdgeS001G023082E2LogP2 q11EdgeS001G023082E2LogP3 q11EdgeS001G023082E2LogP2_exact hBridge19
theorem q11EdgeS001G023082E2LogP4_exact : (q11EdgeS001G023082E2LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G023082E2LogP4 := by
  have hBridge1 : q11EdgeS001G023082E2LogP4 = N3.frac (178958050286725883542881817945141787098432983402049881645712456909272812552263110504150390625) (142596974799286455679934641711894868749307008727272908241788455351546332156156820081298605438064481) := rfl
  have hBridge2 : q11EdgeS001G023082E2LogP3 = N3.frac (1547260468261443884099746667514155485271821113461731360210459228515625) (41265084049804585781700088025557966976823177437192030294002380264177544489) := rfl
  have hBridge3 : q11EdgeS001G023082E2LogY = N3.frac (-340090033525) (1858933222027) := rfl
  have hInt4 : (1858933222027 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1858933222027 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3455632723955683677988729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-340090033525 : Int) * (-340090033525 : Int) * (3455632723955683677988729 : Int) = (115661230903035623925625 : Int) * 1858933222027 * 1858933222027 := rfl
  have hBridge8 : (q11EdgeS001G023082E2LogY * q11EdgeS001G023082E2LogY) = N3.frac (115661230903035623925625) (3455632723955683677988729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G023082E2LogY ^ 2) = (q11EdgeS001G023082E2LogY * q11EdgeS001G023082E2LogY) := pow_two q11EdgeS001G023082E2LogY
  have hBridge10 : (q11EdgeS001G023082E2LogY ^ 2) = N3.frac (115661230903035623925625) (3455632723955683677988729) := hBridge9.trans hBridge8
  have hInt11 : (41265084049804585781700088025557966976823177437192030294002380264177544489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3455632723955683677988729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (142596974799286455679934641711894868749307008727272908241788455351546332156156820081298605438064481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1547260468261443884099746667514155485271821113461731360210459228515625 : Int) * (115661230903035623925625 : Int) * (142596974799286455679934641711894868749307008727272908241788455351546332156156820081298605438064481 : Int) = (178958050286725883542881817945141787098432983402049881645712456909272812552263110504150390625 : Int) * 41265084049804585781700088025557966976823177437192030294002380264177544489 * 3455632723955683677988729 := rfl
  have hBridge15 : (q11EdgeS001G023082E2LogP3 * (q11EdgeS001G023082E2LogY ^ 2)) = N3.frac (178958050286725883542881817945141787098432983402049881645712456909272812552263110504150390625) (142596974799286455679934641711894868749307008727272908241788455351546332156156820081298605438064481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (142596974799286455679934641711894868749307008727272908241788455351546332156156820081298605438064481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (142596974799286455679934641711894868749307008727272908241788455351546332156156820081298605438064481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (178958050286725883542881817945141787098432983402049881645712456909272812552263110504150390625 : Int) * 142596974799286455679934641711894868749307008727272908241788455351546332156156820081298605438064481 = (178958050286725883542881817945141787098432983402049881645712456909272812552263110504150390625 : Int) * 142596974799286455679934641711894868749307008727272908241788455351546332156156820081298605438064481 := rfl
  have hBridge19 : (q11EdgeS001G023082E2LogP3 * (q11EdgeS001G023082E2LogY ^ 2)) = q11EdgeS001G023082E2LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G023082E2LogY ^ 2) 3 q11EdgeS001G023082E2LogP3 q11EdgeS001G023082E2LogP4 q11EdgeS001G023082E2LogP3_exact hBridge19
theorem q11EdgeS001G023082E2LogP5_exact : (q11EdgeS001G023082E2LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G023082E2LogP5 := by
  have hBridge1 : q11EdgeS001G023082E2LogP5 = N3.frac (20698508376170062960593350980193547258046566204089332005703331602983127407592612331276739457389802494144439697265625) (492762772453498234644519543637725818334762744100141059257685414919331785408954037414697322736389037069795710821348693234649) := rfl
  have hBridge2 : q11EdgeS001G023082E2LogP4 = N3.frac (178958050286725883542881817945141787098432983402049881645712456909272812552263110504150390625) (142596974799286455679934641711894868749307008727272908241788455351546332156156820081298605438064481) := rfl
  have hBridge3 : q11EdgeS001G023082E2LogY = N3.frac (-340090033525) (1858933222027) := rfl
  have hInt4 : (1858933222027 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1858933222027 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3455632723955683677988729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-340090033525 : Int) * (-340090033525 : Int) * (3455632723955683677988729 : Int) = (115661230903035623925625 : Int) * 1858933222027 * 1858933222027 := rfl
  have hBridge8 : (q11EdgeS001G023082E2LogY * q11EdgeS001G023082E2LogY) = N3.frac (115661230903035623925625) (3455632723955683677988729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G023082E2LogY ^ 2) = (q11EdgeS001G023082E2LogY * q11EdgeS001G023082E2LogY) := pow_two q11EdgeS001G023082E2LogY
  have hBridge10 : (q11EdgeS001G023082E2LogY ^ 2) = N3.frac (115661230903035623925625) (3455632723955683677988729) := hBridge9.trans hBridge8
  have hInt11 : (142596974799286455679934641711894868749307008727272908241788455351546332156156820081298605438064481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3455632723955683677988729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (492762772453498234644519543637725818334762744100141059257685414919331785408954037414697322736389037069795710821348693234649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (178958050286725883542881817945141787098432983402049881645712456909272812552263110504150390625 : Int) * (115661230903035623925625 : Int) * (492762772453498234644519543637725818334762744100141059257685414919331785408954037414697322736389037069795710821348693234649 : Int) = (20698508376170062960593350980193547258046566204089332005703331602983127407592612331276739457389802494144439697265625 : Int) * 142596974799286455679934641711894868749307008727272908241788455351546332156156820081298605438064481 * 3455632723955683677988729 := rfl
  have hBridge15 : (q11EdgeS001G023082E2LogP4 * (q11EdgeS001G023082E2LogY ^ 2)) = N3.frac (20698508376170062960593350980193547258046566204089332005703331602983127407592612331276739457389802494144439697265625) (492762772453498234644519543637725818334762744100141059257685414919331785408954037414697322736389037069795710821348693234649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (492762772453498234644519543637725818334762744100141059257685414919331785408954037414697322736389037069795710821348693234649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (492762772453498234644519543637725818334762744100141059257685414919331785408954037414697322736389037069795710821348693234649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (20698508376170062960593350980193547258046566204089332005703331602983127407592612331276739457389802494144439697265625 : Int) * 492762772453498234644519543637725818334762744100141059257685414919331785408954037414697322736389037069795710821348693234649 = (20698508376170062960593350980193547258046566204089332005703331602983127407592612331276739457389802494144439697265625 : Int) * 492762772453498234644519543637725818334762744100141059257685414919331785408954037414697322736389037069795710821348693234649 := rfl
  have hBridge19 : (q11EdgeS001G023082E2LogP4 * (q11EdgeS001G023082E2LogY ^ 2)) = q11EdgeS001G023082E2LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G023082E2LogY ^ 2) 4 q11EdgeS001G023082E2LogP4 q11EdgeS001G023082E2LogP5 q11EdgeS001G023082E2LogP4_exact hBridge19
theorem q11EdgeS001G023082E2LogP6_exact : (q11EdgeS001G023082E2LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G023082E2LogP6 := by
  have hBridge1 : q11EdgeS001G023082E2LogP6 = N3.frac (2394014956644622597004176479451946993884754354233078025507922266383235730263476313163662069456121736380527902439683711867392063140869140625) (1702807161637436834214616355250809876543464436799107720127284305976523380171365210563574529644441087050610339100476618124499054433542652237574271121) := rfl
  have hBridge2 : q11EdgeS001G023082E2LogP5 = N3.frac (20698508376170062960593350980193547258046566204089332005703331602983127407592612331276739457389802494144439697265625) (492762772453498234644519543637725818334762744100141059257685414919331785408954037414697322736389037069795710821348693234649) := rfl
  have hBridge3 : q11EdgeS001G023082E2LogY = N3.frac (-340090033525) (1858933222027) := rfl
  have hInt4 : (1858933222027 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1858933222027 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3455632723955683677988729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-340090033525 : Int) * (-340090033525 : Int) * (3455632723955683677988729 : Int) = (115661230903035623925625 : Int) * 1858933222027 * 1858933222027 := rfl
  have hBridge8 : (q11EdgeS001G023082E2LogY * q11EdgeS001G023082E2LogY) = N3.frac (115661230903035623925625) (3455632723955683677988729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G023082E2LogY ^ 2) = (q11EdgeS001G023082E2LogY * q11EdgeS001G023082E2LogY) := pow_two q11EdgeS001G023082E2LogY
  have hBridge10 : (q11EdgeS001G023082E2LogY ^ 2) = N3.frac (115661230903035623925625) (3455632723955683677988729) := hBridge9.trans hBridge8
  have hInt11 : (492762772453498234644519543637725818334762744100141059257685414919331785408954037414697322736389037069795710821348693234649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3455632723955683677988729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1702807161637436834214616355250809876543464436799107720127284305976523380171365210563574529644441087050610339100476618124499054433542652237574271121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (20698508376170062960593350980193547258046566204089332005703331602983127407592612331276739457389802494144439697265625 : Int) * (115661230903035623925625 : Int) * (1702807161637436834214616355250809876543464436799107720127284305976523380171365210563574529644441087050610339100476618124499054433542652237574271121 : Int) = (2394014956644622597004176479451946993884754354233078025507922266383235730263476313163662069456121736380527902439683711867392063140869140625 : Int) * 492762772453498234644519543637725818334762744100141059257685414919331785408954037414697322736389037069795710821348693234649 * 3455632723955683677988729 := rfl
  have hBridge15 : (q11EdgeS001G023082E2LogP5 * (q11EdgeS001G023082E2LogY ^ 2)) = N3.frac (2394014956644622597004176479451946993884754354233078025507922266383235730263476313163662069456121736380527902439683711867392063140869140625) (1702807161637436834214616355250809876543464436799107720127284305976523380171365210563574529644441087050610339100476618124499054433542652237574271121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1702807161637436834214616355250809876543464436799107720127284305976523380171365210563574529644441087050610339100476618124499054433542652237574271121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1702807161637436834214616355250809876543464436799107720127284305976523380171365210563574529644441087050610339100476618124499054433542652237574271121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2394014956644622597004176479451946993884754354233078025507922266383235730263476313163662069456121736380527902439683711867392063140869140625 : Int) * 1702807161637436834214616355250809876543464436799107720127284305976523380171365210563574529644441087050610339100476618124499054433542652237574271121 = (2394014956644622597004176479451946993884754354233078025507922266383235730263476313163662069456121736380527902439683711867392063140869140625 : Int) * 1702807161637436834214616355250809876543464436799107720127284305976523380171365210563574529644441087050610339100476618124499054433542652237574271121 := rfl
  have hBridge19 : (q11EdgeS001G023082E2LogP5 * (q11EdgeS001G023082E2LogY ^ 2)) = q11EdgeS001G023082E2LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G023082E2LogY ^ 2) 5 q11EdgeS001G023082E2LogP5 q11EdgeS001G023082E2LogP6 q11EdgeS001G023082E2LogP5_exact hBridge19
def q11EdgeS001G023082E2LogPositive : QI := ⟨((-1931136773319 : Rat) / 1099511627776), ((-965568386073 : Rat) / 549755813888)⟩
theorem q11EdgeS001G023082E2LogPositive_exact : logPos q11EdgeS001G023082E2LogArgument q11EdgeS001G023082E2LogK = q11EdgeS001G023082E2LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G023082E2LogArgument q11EdgeS001G023082E2LogK q11EdgeS001G023082E2LogDown q11EdgeS001G023082E2LogUp q11EdgeS001G023082E2LogY q11EdgeS001G023082E2LogH0 q11EdgeS001G023082E2LogP6 q11EdgeS001G023082E2LogPositive
    q11EdgeS001G023082E2LogDown_exact q11EdgeS001G023082E2LogUp_exact q11EdgeS001G023082E2LogY_exact q11EdgeS001G023082E2LogH0_exact q11EdgeS001G023082E2LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G023082E2LogDown = N3.frac (759421594251) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G023082E2LogUp = N3.frac (189855398563) (274877906944) := rfl
  have hBridge6 : q11EdgeS001G023082E2LogY = N3.frac (-340090033525) (1858933222027) := rfl
  have hBridge7 : q11EdgeS001G023082E2LogH0 = N3.frac (4485361811855356161216862693214815345346779085608310477832864874863836281816606087681158622923769284009511527406081091288716) (4434864952081484111800675892739532365012864696901269533319168734273986068680586336732275904627501333628161397392138239111841) := rfl
  have hBridge8 : q11EdgeS001G023082E2LogP6 = N3.frac (2394014956644622597004176479451946993884754354233078025507922266383235730263476313163662069456121736380527902439683711867392063140869140625) (1702807161637436834214616355250809876543464436799107720127284305976523380171365210563574529644441087050610339100476618124499054433542652237574271121) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (759421594251 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 759421594250 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G023082E2LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1858933222027 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1858933222026 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-340090033525 : Int) * 1 < (0 : Int) * 1858933222027 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 340090033524 rfl
  have hBridge16 : q11EdgeS001G023082E2LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS001G023082E2LogY) = N3.frac (340090033525) (1858933222027) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-340090033525) (1858933222027))
  have hInt18 : (1858933222027 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4434864952081484111800675892739532365012864696901269533319168734273986068680586336732275904627501333628161397392138239111841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (8244117794627450220197638730086643555170612016316077736279772966965220309260913271645282429873937213355637552398150292031168740937721707 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-340090033525 : Int) * (4485361811855356161216862693214815345346779085608310477832864874863836281816606087681158622923769284009511527406081091288716 : Int) * (8244117794627450220197638730086643555170612016316077736279772966965220309260913271645282429873937213355637552398150292031168740937721707 : Int) = (-1525426848965642819319058138130748340825670551975299155424787784639237010893120912261204325580987529318160021774408074625248009894203900 : Int) * 1858933222027 * 4434864952081484111800675892739532365012864696901269533319168734273986068680586336732275904627501333628161397392138239111841 := rfl
  have hBridge22 : (q11EdgeS001G023082E2LogY * q11EdgeS001G023082E2LogH0) = N3.frac (-1525426848965642819319058138130748340825670551975299155424787784639237010893120912261204325580987529318160021774408074625248009894203900) (8244117794627450220197638730086643555170612016316077736279772966965220309260913271645282429873937213355637552398150292031168740937721707) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (8244117794627450220197638730086643555170612016316077736279772966965220309260913271645282429873937213355637552398150292031168740937721707 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (8244117794627450220197638730086643555170612016316077736279772966965220309260913271645282429873937213355637552398150292031168740937721707 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-1525426848965642819319058138130748340825670551975299155424787784639237010893120912261204325580987529318160021774408074625248009894203900 : Int) * (8244117794627450220197638730086643555170612016316077736279772966965220309260913271645282429873937213355637552398150292031168740937721707 : Int) = (-3050853697931285638638116276261496681651341103950598310849575569278474021786241824522408651161975058636320043548816149250496019788407800 : Int) * 1 * 8244117794627450220197638730086643555170612016316077736279772966965220309260913271645282429873937213355637552398150292031168740937721707 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS001G023082E2LogY * q11EdgeS001G023082E2LogH0)) = N3.frac (-3050853697931285638638116276261496681651341103950598310849575569278474021786241824522408651161975058636320043548816149250496019788407800) (8244117794627450220197638730086643555170612016316077736279772966965220309260913271645282429873937213355637552398150292031168740937721707) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1858933222027 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1702807161637436834214616355250809876543464436799107720127284305976523380171365210563574529644441087050610339100476618124499054433542652237574271121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3165404803473331043412267415284079263504136435208054220694862773462409139721652974276280896914291896640573464080928060621551493083460301868125100889676587182267 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (340090033525 : Int) * (2394014956644622597004176479451946993884754354233078025507922266383235730263476313163662069456121736380527902439683711867392063140869140625 : Int) * (3165404803473331043412267415284079263504136435208054220694862773462409139721652974276280896914291896640573464080928060621551493083460301868125100889676587182267 : Int) = (814180626864621120526122943461829126776789078317517231358930088727368620003283516426873232013103319842134946497909962859377807107897102832794189453125 : Int) * 1858933222027 * 1702807161637436834214616355250809876543464436799107720127284305976523380171365210563574529644441087050610339100476618124499054433542652237574271121 := rfl
  have hBridge32 : ((-q11EdgeS001G023082E2LogY) * q11EdgeS001G023082E2LogP6) = N3.frac (814180626864621120526122943461829126776789078317517231358930088727368620003283516426873232013103319842134946497909962859377807107897102832794189453125) (3165404803473331043412267415284079263504136435208054220694862773462409139721652974276280896914291896640573464080928060621551493083460301868125100889676587182267) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1858933222027 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1858933222027 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3455632723955683677988729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-340090033525 : Int) * (-340090033525 : Int) * (3455632723955683677988729 : Int) = (115661230903035623925625 : Int) * 1858933222027 * 1858933222027 := rfl
  have hBridge37 : (q11EdgeS001G023082E2LogY * q11EdgeS001G023082E2LogY) = N3.frac (115661230903035623925625) (3455632723955683677988729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS001G023082E2LogY ^ 2) = (q11EdgeS001G023082E2LogY * q11EdgeS001G023082E2LogY) := pow_two q11EdgeS001G023082E2LogY
  have hBridge39 : (q11EdgeS001G023082E2LogY ^ 2) = N3.frac (115661230903035623925625) (3455632723955683677988729) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3455632723955683677988729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3455632723955683677988729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3455632723955683677988729 - (115661230903035623925625 : Int) * 1) * (3455632723955683677988729 : Int) = (3339971493052648054063104 : Int) * 1 * 3455632723955683677988729 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS001G023082E2LogY ^ 2)) = N3.frac (3339971493052648054063104) (3455632723955683677988729) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (3165404803473331043412267415284079263504136435208054220694862773462409139721652974276280896914291896640573464080928060621551493083460301868125100889676587182267 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3455632723955683677988729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (3059457602158194338898981100309950965283495746094856936922217513842370174570979794967983005347024449509649606434026424698712051154022023036848289588360240955392 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3339971493052648054063104 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (814180626864621120526122943461829126776789078317517231358930088727368620003283516426873232013103319842134946497909962859377807107897102832794189453125 : Int) * 3455632723955683677988729 * (3059457602158194338898981100309950965283495746094856936922217513842370174570979794967983005347024449509649606434026424698712051154022023036848289588360240955392 : Int) = (814180626864621120526122943461829126776789078317517231358930088727368620003283516426873232013103319842134946497909962859377807107897102832794189453125 : Int) * 3165404803473331043412267415284079263504136435208054220694862773462409139721652974276280896914291896640573464080928060621551493083460301868125100889676587182267 * (3339971493052648054063104 : Int) := rfl
  have hBridge50 : (((-q11EdgeS001G023082E2LogY) * q11EdgeS001G023082E2LogP6) / ((1 : Rat) - (q11EdgeS001G023082E2LogY ^ 2))) = N3.frac (814180626864621120526122943461829126776789078317517231358930088727368620003283516426873232013103319842134946497909962859377807107897102832794189453125) (3059457602158194338898981100309950965283495746094856936922217513842370174570979794967983005347024449509649606434026424698712051154022023036848289588360240955392) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (3059457602158194338898981100309950965283495746094856936922217513842370174570979794967983005347024449509649606434026424698712051154022023036848289588360240955392 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (1529728801079097169449490550154975482641747873047428468461108756921185087285489897483991502673512224754824803217013212349356025577011011518424144794180120477696 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (814180626864621120526122943461829126776789078317517231358930088727368620003283516426873232013103319842134946497909962859377807107897102832794189453125 : Int) * (1529728801079097169449490550154975482641747873047428468461108756921185087285489897483991502673512224754824803217013212349356025577011011518424144794180120477696 : Int) = (814180626864621120526122943461829126776789078317517231358930088727368620003283516426873232013103319842134946497909962859377807107897102832794189453125 : Int) * 1 * 3059457602158194338898981100309950965283495746094856936922217513842370174570979794967983005347024449509649606434026424698712051154022023036848289588360240955392 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS001G023082E2LogY) * q11EdgeS001G023082E2LogP6) / ((1 : Rat) - (q11EdgeS001G023082E2LogY ^ 2)))) = N3.frac (814180626864621120526122943461829126776789078317517231358930088727368620003283516426873232013103319842134946497909962859377807107897102832794189453125) (1529728801079097169449490550154975482641747873047428468461108756921185087285489897483991502673512224754824803217013212349356025577011011518424144794180120477696) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (-2 : Rat) = N3.frac (-2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (-2 : Int)
  have hBridge61 : (q11EdgeS001G023082E2LogK : Rat) = (-2 : Rat) := by simp only [q11EdgeS001G023082E2LogK, Int.cast_ofNat, Int.cast_neg]
  have hBridge62 : (q11EdgeS001G023082E2LogK : Rat) = N3.frac (-2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (-2 : Int) * 1 < (0 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1 rfl
  have hBridge66 : (q11EdgeS001G023082E2LogK : Rat) < (0 : Rat) := by simpa only [hBridge62, hBridge1] using N3.lt hInt63 hInt64 hInt65
  have hInt67 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((189855398563 : Int) * 1099511627776 - (759421594251 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS001G023082E2LogUp - q11EdgeS001G023082E2LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (759421594251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (759421594251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (759421594251 : Int) = (1 : Int) * 1099511627776 * (759421594251 : Int) := rfl
  have hBridge77 : ((q11EdgeS001G023082E2LogUp - q11EdgeS001G023082E2LogDown) / q11EdgeS001G023082E2LogDown) = N3.frac (1) (759421594251) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (8244117794627450220197638730086643555170612016316077736279772966965220309260913271645282429873937213355637552398150292031168740937721707 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (1529728801079097169449490550154975482641747873047428468461108756921185087285489897483991502673512224754824803217013212349356025577011011518424144794180120477696 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (1529728801079097169449490550154975482641747873047428468461108756921185087285489897483991502673512224754824803217013212349356025577011011518424144794180120477696 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-3050853697931285638638116276261496681651341103950598310849575569278474021786241824522408651161975058636320043548816149250496019788407800 : Int) * 1529728801079097169449490550154975482641747873047428468461108756921185087285489897483991502673512224754824803217013212349356025577011011518424144794180120477696 - (814180626864621120526122943461829126776789078317517231358930088727368620003283516426873232013103319842134946497909962859377807107897102832794189453125 : Int) * 8244117794627450220197638730086643555170612016316077736279772966965220309260913271645282429873937213355637552398150292031168740937721707) * (1529728801079097169449490550154975482641747873047428468461108756921185087285489897483991502673512224754824803217013212349356025577011011518424144794180120477696 : Int) = (-566098021956666661104560831208312466314111867739442086136610117734761511369780513979366921720367194257182058788480941526183117664553507781105650791746905331525 : Int) * 8244117794627450220197638730086643555170612016316077736279772966965220309260913271645282429873937213355637552398150292031168740937721707 * 1529728801079097169449490550154975482641747873047428468461108756921185087285489897483991502673512224754824803217013212349356025577011011518424144794180120477696 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS001G023082E2LogY * q11EdgeS001G023082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS001G023082E2LogY) * q11EdgeS001G023082E2LogP6) / ((1 : Rat) - (q11EdgeS001G023082E2LogY ^ 2))))) = N3.frac (-566098021956666661104560831208312466314111867739442086136610117734761511369780513979366921720367194257182058788480941526183117664553507781105650791746905331525) (1529728801079097169449490550154975482641747873047428468461108756921185087285489897483991502673512224754824803217013212349356025577011011518424144794180120477696) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (-2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (-346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS001G023082E2LogK : Rat) * L2.hi) = N3.frac (-346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (1529728801079097169449490550154975482641747873047428468461108756921185087285489897483991502673512224754824803217013212349356025577011011518424144794180120477696 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (729431534328030190205331111028182736702798782848085626822046640835373443262810658208842994057422745110905076607233625578573239124780183562480995556917248000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-566098021956666661104560831208312466314111867739442086136610117734761511369780513979366921720367194257182058788480941526183117664553507781105650791746905331525 : Int) * 250000000000000000000 + (-346573590279972654709 : Int) * 1529728801079097169449490550154975482641747873047428468461108756921185087285489897483991502673512224754824803217013212349356025577011011518424144794180120477696) * (729431534328030190205331111028182736702798782848085626822046640835373443262810658208842994057422745110905076607233625578573239124780183562480995556917248000000000000000000000 : Int) = (-1281143394916205365512884311409195914028470246146756642390944719087870672596420065964243168287923601225973711072267571021576202171081645782716934429310086585499722274578098953 : Int) * 1529728801079097169449490550154975482641747873047428468461108756921185087285489897483991502673512224754824803217013212349356025577011011518424144794180120477696 * 250000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS001G023082E2LogY * q11EdgeS001G023082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS001G023082E2LogY) * q11EdgeS001G023082E2LogP6) / ((1 : Rat) - (q11EdgeS001G023082E2LogY ^ 2))))) + ((q11EdgeS001G023082E2LogK : Rat) * L2.hi)) = N3.frac (-1281143394916205365512884311409195914028470246146756642390944719087870672596420065964243168287923601225973711072267571021576202171081645782716934429310086585499722274578098953) (729431534328030190205331111028182736702798782848085626822046640835373443262810658208842994057422745110905076607233625578573239124780183562480995556917248000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (8244117794627450220197638730086643555170612016316077736279772966965220309260913271645282429873937213355637552398150292031168740937721707 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1529728801079097169449490550154975482641747873047428468461108756921185087285489897483991502673512224754824803217013212349356025577011011518424144794180120477696 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (1529728801079097169449490550154975482641747873047428468461108756921185087285489897483991502673512224754824803217013212349356025577011011518424144794180120477696 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-3050853697931285638638116276261496681651341103950598310849575569278474021786241824522408651161975058636320043548816149250496019788407800 : Int) * 1529728801079097169449490550154975482641747873047428468461108756921185087285489897483991502673512224754824803217013212349356025577011011518424144794180120477696 + (814180626864621120526122943461829126776789078317517231358930088727368620003283516426873232013103319842134946497909962859377807107897102832794189453125 : Int) * 8244117794627450220197638730086643555170612016316077736279772966965220309260913271645282429873937213355637552398150292031168740937721707) * (1529728801079097169449490550154975482641747873047428468461108756921185087285489897483991502673512224754824803217013212349356025577011011518424144794180120477696 : Int) = (-566098020328305407375318590156066579390453614185863929501575655016901333915043273972799888866620730230975419104211048530363191945797893565311445126158526425275 : Int) * 8244117794627450220197638730086643555170612016316077736279772966965220309260913271645282429873937213355637552398150292031168740937721707 * 1529728801079097169449490550154975482641747873047428468461108756921185087285489897483991502673512224754824803217013212349356025577011011518424144794180120477696 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS001G023082E2LogY * q11EdgeS001G023082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS001G023082E2LogY) * q11EdgeS001G023082E2LogP6) / ((1 : Rat) - (q11EdgeS001G023082E2LogY ^ 2))))) = N3.frac (-566098020328305407375318590156066579390453614185863929501575655016901333915043273972799888866620730230975419104211048530363191945797893565311445126158526425275) (1529728801079097169449490550154975482641747873047428468461108756921185087285489897483991502673512224754824803217013212349356025577011011518424144794180120477696) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (1529728801079097169449490550154975482641747873047428468461108756921185087285489897483991502673512224754824803217013212349356025577011011518424144794180120477696 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (759421594251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (509909600359699056483163516718325160880582624349142822820369585640395029095163299161330500891170741584941601072337737449785341859003670506141381598060040159232 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-566098020328305407375318590156066579390453614185863929501575655016901333915043273972799888866620730230975419104211048530363191945797893565311445126158526425275 : Int) * 759421594251 + (1 : Int) * 1529728801079097169449490550154975482641747873047428468461108756921185087285489897483991502673512224754824803217013212349356025577011011518424144794180120477696) * (509909600359699056483163516718325160880582624349142822820369585640395029095163299161330500891170741584941601072337737449785341859003670506141381598060040159232 : Int) = (-188699340108763691097258203010607236434406823472261166183528341590616242680906894994117450297851423695499810421704817772904503780447988217794469646296956265193 : Int) * 1529728801079097169449490550154975482641747873047428468461108756921185087285489897483991502673512224754824803217013212349356025577011011518424144794180120477696 * 759421594251 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS001G023082E2LogY * q11EdgeS001G023082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS001G023082E2LogY) * q11EdgeS001G023082E2LogP6) / ((1 : Rat) - (q11EdgeS001G023082E2LogY ^ 2))))) + ((q11EdgeS001G023082E2LogUp - q11EdgeS001G023082E2LogDown) / q11EdgeS001G023082E2LogDown)) = N3.frac (-188699340108763691097258203010607236434406823472261166183528341590616242680906894994117450297851423695499810421704817772904503780447988217794469646296956265193) (509909600359699056483163516718325160880582624349142822820369585640395029095163299161330500891170741584941601072337737449785341859003670506141381598060040159232) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (-2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (-693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS001G023082E2LogK : Rat) * L2.lo) = N3.frac (-693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (509909600359699056483163516718325160880582624349142822820369585640395029095163299161330500891170741584941601072337737449785341859003670506141381598060040159232 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (243143844776010063401777037009394245567599594282695208940682213611791147754270219402947664685807581703635025535744541859524413041593394520826998518972416000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-188699340108763691097258203010607236434406823472261166183528341590616242680906894994117450297851423695499810421704817772904503780447988217794469646296956265193 : Int) * 500000000000000000000 + (-693147180559945309417 : Int) * 509909600359699056483163516718325160880582624349142822820369585640395029095163299161330500891170741584941601072337737449785341859003670506141381598060040159232) * (243143844776010063401777037009394245567599594282695208940682213611791147754270219402947664685807581703635025535744541859524413041593394520826998518972416000000000000000000000 : Int) = (-427047798046260567805008996273957741760705956653625877309186603357880674443713106738120325066244070242659665678964387328793417550062282254552114894912473065689574126877411069 : Int) * 509909600359699056483163516718325160880582624349142822820369585640395029095163299161330500891170741584941601072337737449785341859003670506141381598060040159232 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS001G023082E2LogY * q11EdgeS001G023082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS001G023082E2LogY) * q11EdgeS001G023082E2LogP6) / ((1 : Rat) - (q11EdgeS001G023082E2LogY ^ 2))))) + ((q11EdgeS001G023082E2LogUp - q11EdgeS001G023082E2LogDown) / q11EdgeS001G023082E2LogDown)) + ((q11EdgeS001G023082E2LogK : Rat) * L2.lo)) = N3.frac (-427047798046260567805008996273957741760705956653625877309186603357880674443713106738120325066244070242659665678964387328793417550062282254552114894912473065689574126877411069) (243143844776010063401777037009394245567599594282695208940682213611791147754270219402947664685807581703635025535744541859524413041593394520826998518972416000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (729431534328030190205331111028182736702798782848085626822046640835373443262810658208842994057422745110905076607233625578573239124780183562480995556917248000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (-1931136773319 : Int) * 729431534328030190205331111028182736702798782848085626822046640835373443262810658208842994057422745110905076607233625578573239124780183562480995556917248000000000000000000000 ≤ (-1281143394916205365512884311409195914028470246146756642390944719087870672596420065964243168287923601225973711072267571021576202171081645782716934429310086585499722274578098953 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 571839854164477484672258779810320637768850679140757547810232694665110765653318600188069967494348167337220209252772240800165710849930007832558807139004675482709196547368681472 rfl
  have hInt115 : (-1281143394916205365512884311409195914028470246146756642390944719087870672596420065964243168287923601225973711072267571021576202171081645782716934429310086585499722274578098953 : Int) * 1099511627776 < ((-1931136773319 : Int)+1) * 729431534328030190205331111028182736702798782848085626822046640835373443262810658208842994057422745110905076607233625578573239124780183562480995556917248000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 157591680163552705533072331217862098933948103707328079011813946170262677609492058020773026563074577773684867354461384778407528274850175729922188417912572517290803452631318527 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS001G023082E2LogY * q11EdgeS001G023082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS001G023082E2LogY) * q11EdgeS001G023082E2LogP6) / ((1 : Rat) - (q11EdgeS001G023082E2LogY ^ 2))))) + ((q11EdgeS001G023082E2LogK : Rat) * L2.hi))) = N3.frac (-1931136773319) 1099511627776 := root129_rdn_cert (-1931136773319 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (243143844776010063401777037009394245567599594282695208940682213611791147754270219402947664685807581703635025535744541859524413041593394520826998518972416000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((-1931136772146 : Int)-1) * 243143844776010063401777037009394245567599594282695208940682213611791147754270219402947664685807581703635025535744541859524413041593394520826998518972416000000000000000000000 < (-427047798046260567805008996273957741760705956653625877309186603357880674443713106738120325066244070242659665678964387328793417550062282254552114894912473065689574126877411069 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 154812602169064774604166020019683714903335440390960089813255778110018154241130354385881550083306063411540183159101065184432416702410651010152532067996527844803803519129747455 rfl
  have hInt119 : (-427047798046260567805008996273957741760705956653625877309186603357880674443713106738120325066244070242659665678964387328793417550062282254552114894912473065689574126877411069 : Int) * 1099511627776 ≤ (-1931136772146 : Int) * 243143844776010063401777037009394245567599594282695208940682213611791147754270219402947664685807581703635025535744541859524413041593394520826998518972416000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 88331242606945288797611016989710530664264153891735119127426435501772993513139865017066114602501518292094842376643476675091996339182743510674466450975888155196196480870252544 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS001G023082E2LogY * q11EdgeS001G023082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS001G023082E2LogY) * q11EdgeS001G023082E2LogP6) / ((1 : Rat) - (q11EdgeS001G023082E2LogY ^ 2))))) + ((q11EdgeS001G023082E2LogUp - q11EdgeS001G023082E2LogDown) / q11EdgeS001G023082E2LogDown)) + ((q11EdgeS001G023082E2LogK : Rat) * L2.lo))) = N3.frac (-1931136772146) 1099511627776 := root129_rup_cert (-1931136772146 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS001G023082E2LogPositive.lo = N3.frac (-1931136773319) (1099511627776) := rfl
  have hBridge122 : q11EdgeS001G023082E2LogPositive.hi = N3.frac (-965568386073) (549755813888) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (-1931136773319 : Int) * 1099511627776 = (-1931136773319 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS001G023082E2LogY * q11EdgeS001G023082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS001G023082E2LogY) * q11EdgeS001G023082E2LogP6) / ((1 : Rat) - (q11EdgeS001G023082E2LogY ^ 2))))) + ((q11EdgeS001G023082E2LogK : Rat) * L2.hi))) = q11EdgeS001G023082E2LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (-1931136772146 : Int) * 549755813888 = (-965568386073 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS001G023082E2LogY * q11EdgeS001G023082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS001G023082E2LogY) * q11EdgeS001G023082E2LogP6) / ((1 : Rat) - (q11EdgeS001G023082E2LogY ^ 2))))) + ((q11EdgeS001G023082E2LogUp - q11EdgeS001G023082E2LogDown) / q11EdgeS001G023082E2LogDown)) + ((q11EdgeS001G023082E2LogK : Rat) * L2.lo))) = q11EdgeS001G023082E2LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_neg (not_le_of_gt hBridge66), abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS001G023082E2LogValue : QI := ⟨((-1931136773319 : Rat) / 1099511627776), ((-965568386073 : Rat) / 549755813888)⟩
theorem q11EdgeS001G023082E2LogValue_exact : logI q11EdgeS001G023082E2LogArgument = q11EdgeS001G023082E2LogValue := by
  refine q11LogI082_exact q11EdgeS001G023082E2LogArgument q11EdgeS001G023082E2LogK q11EdgeS001G023082E2LogPositive q11EdgeS001G023082E2LogValue q11EdgeS001G023082E2LogK_exact q11EdgeS001G023082E2LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G023082E2LogArgument = N3.frac (16942766890823993408056873504170919200161) (98120829558513495592165638154404025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (98120829558513495592165638154404025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 98120829558513495592165638154404024999999 rfl
  have hInt7 : (0 : Int) * 98120829558513495592165638154404025000000 < (16942766890823993408056873504170919200161 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 16942766890823993408056873504170919200160 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G023082E2LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G023082E2LogPositive.lo = N3.frac (-1931136773319) (1099511627776) := rfl
  have hBridge10 : q11EdgeS001G023082E2LogPositive.hi = N3.frac (-965568386073) (549755813888) := rfl
  have hBridge11 : q11EdgeS001G023082E2LogValue.lo = N3.frac (-1931136773319) (1099511627776) := rfl
  have hBridge12 : q11EdgeS001G023082E2LogValue.hi = N3.frac (-965568386073) (549755813888) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (-1931136773319 : Int) * 1099511627776 = (-1931136773319 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS001G023082E2LogPositive.lo = q11EdgeS001G023082E2LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (-965568386073 : Int) * 549755813888 = (-965568386073 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS001G023082E2LogPositive.hi = q11EdgeS001G023082E2LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G023082E2AtanMagnitude : Rat := ((125403594043898828369 : Rat) / 34881305762500000000)
def q11EdgeS001G023082E2AtanReduced : Rat := ((34881305762500000000 : Rat) / 125403594043898828369)
def q11EdgeS001G023082E2AtanRatio : Rat := ((14121629006101171631 : Rat) / 536495681938095313476)
def q11EdgeS001G023082E2AtanDown : Rat := ((28941323887 : Rat) / 1099511627776)
def q11EdgeS001G023082E2AtanUp : Rat := ((1808832743 : Rat) / 68719476736)
def q11EdgeS001G023082E2AtanIndex : Nat := 1
theorem q11EdgeS001G023082E2AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G023082E2AtanArgument = q11EdgeS001G023082E2AtanMagnitude := by
  have hBridge1 : q11EdgeS001G023082E2AtanArgument = N3.frac (125403594043898828369) (34881305762500000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (34881305762500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 34881305762499999999 rfl
  have hInt5 : (0 : Int) * 34881305762500000000 ≤ (125403594043898828369 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 125403594043898828369 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G023082E2AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G023082E2AtanMagnitude = N3.frac (125403594043898828369) (34881305762500000000) := rfl
  have hInt8 : (34881305762500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (34881305762500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (125403594043898828369 : Int) * 34881305762500000000 = (125403594043898828369 : Int) * 34881305762500000000 := rfl
  have hBridge11 : q11EdgeS001G023082E2AtanArgument = q11EdgeS001G023082E2AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G023082E2AtanReduced_exact : q11AtanPArg082 q11EdgeS001G023082E2AtanMagnitude = q11EdgeS001G023082E2AtanReduced := by
  have hBridge1 : q11EdgeS001G023082E2AtanMagnitude = N3.frac (125403594043898828369) (34881305762500000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (34881305762500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 34881305762499999999 rfl
  have hInt5 : (1 : Int) * 34881305762500000000 < (125403594043898828369 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 90522288281398828368 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G023082E2AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (34881305762500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (125403594043898828369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (125403594043898828369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 34881305762500000000 * (125403594043898828369 : Int) = (34881305762500000000 : Int) * 1 * (125403594043898828369 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G023082E2AtanMagnitude) = N3.frac (34881305762500000000) (125403594043898828369) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G023082E2AtanReduced = N3.frac (34881305762500000000) (125403594043898828369) := rfl
  have hInt14 : (125403594043898828369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (125403594043898828369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (34881305762500000000 : Int) * 125403594043898828369 = (34881305762500000000 : Int) * 125403594043898828369 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G023082E2AtanMagnitude) = q11EdgeS001G023082E2AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G023082E2AtanIndex_exact : atIdx q11EdgeS001G023082E2AtanReduced = q11EdgeS001G023082E2AtanIndex := by
  have hBridge1 : q11EdgeS001G023082E2AtanReduced = N3.frac (34881305762500000000) (125403594043898828369) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (125403594043898828369 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 125403594043898828368 rfl
  have hInt12 : (1 : Int) * 125403594043898828369 ≤ (34881305762500000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 153646852056101171631 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS001G023082E2AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (125403594043898828369 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 125403594043898828368 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (34881305762500000000 : Int) * 8 < (3 : Int) * 125403594043898828369 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 97160336031696485106 rfl
  have hBridge25 : q11EdgeS001G023082E2AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS001G023082E2AtanIndex]
theorem q11EdgeS001G023082E2AtanRatio_exact : (q11EdgeS001G023082E2AtanReduced - (q11EdgeS001G023082E2AtanIndex : Rat) / 4) / (1 + q11EdgeS001G023082E2AtanReduced * ((q11EdgeS001G023082E2AtanIndex : Rat) / 4)) = q11EdgeS001G023082E2AtanRatio := by
  have hBridge1 : q11EdgeS001G023082E2AtanReduced = N3.frac (34881305762500000000) (125403594043898828369) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS001G023082E2AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS001G023082E2AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS001G023082E2AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G023082E2AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (125403594043898828369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (501614376175595313476 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((34881305762500000000 : Int) * 4 - (1 : Int) * 125403594043898828369) * (501614376175595313476 : Int) = (14121629006101171631 : Int) * 125403594043898828369 * 4 := rfl
  have hBridge16 : (q11EdgeS001G023082E2AtanReduced - ((q11EdgeS001G023082E2AtanIndex : Rat) / (4 : Rat))) = N3.frac (14121629006101171631) (501614376175595313476) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (125403594043898828369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (125403594043898828369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (34881305762500000000 : Int) * (1 : Int) * (125403594043898828369 : Int) = (8720326440625000000 : Int) * 125403594043898828369 * 4 := rfl
  have hBridge22 : (q11EdgeS001G023082E2AtanReduced * ((q11EdgeS001G023082E2AtanIndex : Rat) / (4 : Rat))) = N3.frac (8720326440625000000) (125403594043898828369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (125403594043898828369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (125403594043898828369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 125403594043898828369 + (8720326440625000000 : Int) * 1) * (125403594043898828369 : Int) = (134123920484523828369 : Int) * 1 * 125403594043898828369 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G023082E2AtanReduced * ((q11EdgeS001G023082E2AtanIndex : Rat) / (4 : Rat)))) = N3.frac (134123920484523828369) (125403594043898828369) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (501614376175595313476 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (125403594043898828369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (536495681938095313476 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (134123920484523828369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (14121629006101171631 : Int) * 125403594043898828369 * (536495681938095313476 : Int) = (14121629006101171631 : Int) * 501614376175595313476 * (134123920484523828369 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G023082E2AtanReduced - ((q11EdgeS001G023082E2AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G023082E2AtanReduced * ((q11EdgeS001G023082E2AtanIndex : Rat) / (4 : Rat))))) = N3.frac (14121629006101171631) (536495681938095313476) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G023082E2AtanRatio = N3.frac (14121629006101171631) (536495681938095313476) := rfl
  have hInt35 : (536495681938095313476 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (536495681938095313476 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (14121629006101171631 : Int) * 536495681938095313476 = (14121629006101171631 : Int) * 536495681938095313476 := rfl
  have hBridge38 : ((q11EdgeS001G023082E2AtanReduced - ((q11EdgeS001G023082E2AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G023082E2AtanReduced * ((q11EdgeS001G023082E2AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G023082E2AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G023082E2AtanDown_exact : rdn q11EdgeS001G023082E2AtanRatio = q11EdgeS001G023082E2AtanDown := by
  have hBridge1 : q11EdgeS001G023082E2AtanRatio = N3.frac (14121629006101171631) (536495681938095313476) := rfl
  have hInt2 : 0 < (536495681938095313476 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (28941323887 : Int) * 536495681938095313476 ≤ (14121629006101171631 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 399723904155851021444 rfl
  have hInt4 : (14121629006101171631 : Int) * 1099511627776 < ((28941323887 : Int)+1) * 536495681938095313476 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 136771777782244292031 rfl
  have hBridge5 : (rdn q11EdgeS001G023082E2AtanRatio) = N3.frac (28941323887) 1099511627776 := root129_rdn_cert (28941323887 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G023082E2AtanDown = N3.frac (28941323887) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (28941323887 : Int) * 1099511627776 = (28941323887 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G023082E2AtanRatio) = q11EdgeS001G023082E2AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G023082E2AtanUp_exact : rup q11EdgeS001G023082E2AtanRatio = q11EdgeS001G023082E2AtanUp := by
  have hBridge1 : q11EdgeS001G023082E2AtanRatio = N3.frac (14121629006101171631) (536495681938095313476) := rfl
  have hInt2 : 0 < (536495681938095313476 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((28941323888 : Int)-1) * 536495681938095313476 < (14121629006101171631 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 399723904155851021443 rfl
  have hInt4 : (14121629006101171631 : Int) * 1099511627776 ≤ (28941323888 : Int) * 536495681938095313476 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 136771777782244292032 rfl
  have hBridge5 : (rup q11EdgeS001G023082E2AtanRatio) = N3.frac (28941323888) 1099511627776 := root129_rup_cert (28941323888 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G023082E2AtanUp = N3.frac (1808832743) (68719476736) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (28941323888 : Int) * 68719476736 = (1808832743 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G023082E2AtanRatio) = q11EdgeS001G023082E2AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G023082E2AtanH0 : Rat := ((1277918610277382453906545674736150182448887487428139172311574736816911713458923182233646833347529630990229239896761210177459 : Rat) / (495 * 2 ^ 400))
def q11EdgeS001G023082E2AtanH1 : Rat := ((352291422155933083540617253609812125310739490992387152078975272528850663813414269481184737046519469 : Rat) / (495 * 2 ^ 320))
def q11EdgeS001G023082E2AtanH2 : Rat := ((174831340851777623084117433484288374190181419344658089842345388678801327859 : Rat) / (495 * 2 ^ 240))
def q11EdgeS001G023082E2AtanH3 : Rat := ((144610736361154328399342731152360596763088083706879 : Rat) / (693 * 2 ^ 160))
def q11EdgeS001G023082E2AtanH4 : Rat := ((13290645613705930790669015 : Rat) / (99 * 2 ^ 80))
def q11EdgeS001G023082E2AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G023082E2AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G023082E2AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G023082E2AtanP1 : Rat := ((837600228332236788769 : Rat) / (1 * 2 ^ 80))
def q11EdgeS001G023082E2AtanP2 : Rat := ((701574142502215204156185762475537124535361 : Rat) / (1 * 2 ^ 160))
def q11EdgeS001G023082E2AtanP3 : Rat := ((587638661951848685694588520157682639985593001836380379828160609 : Rat) / (1 * 2 ^ 240))
def q11EdgeS001G023082E2AtanP4 : Rat := ((492206277427718566162681831888420853421574920886788360193112064271523436770139400321 : Rat) / (1 * 2 ^ 320))
def q11EdgeS001G023082E2AtanP5 : Rat := ((412272090360017357562224133412969452057532981309054390583468579651665545492136029224686604739132407794849 : Rat) / (1 * 2 ^ 400))
def q11EdgeS001G023082E2AtanP6 : Rat := ((345319197020559096178371626321379835386983501150271953563541464018483094645036367722318121450179799630093427742431616299250881 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS001G023082E2AtanH6_exact : hsum (-q11EdgeS001G023082E2AtanDown ^ 2) 6 0 = q11EdgeS001G023082E2AtanH6 := by
  have hBridge1 : q11EdgeS001G023082E2AtanDown = N3.frac (28941323887) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (28941323887 : Int) * (28941323887 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (837600228332236788769 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G023082E2AtanDown * q11EdgeS001G023082E2AtanDown) = N3.frac (837600228332236788769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G023082E2AtanDown ^ 2) = (q11EdgeS001G023082E2AtanDown * q11EdgeS001G023082E2AtanDown) := pow_two q11EdgeS001G023082E2AtanDown
  have hBridge8 : (q11EdgeS001G023082E2AtanDown ^ 2) = N3.frac (837600228332236788769) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G023082E2AtanDown ^ 2)) = N3.frac (-837600228332236788769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (837600228332236788769) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G023082E2AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G023082E2AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G023082E2AtanH5_exact : hsum (-q11EdgeS001G023082E2AtanDown ^ 2) 5 1 = q11EdgeS001G023082E2AtanH5 := by
  have hBridge1 : q11EdgeS001G023082E2AtanDown = N3.frac (28941323887) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (28941323887 : Int) * (28941323887 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (837600228332236788769 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G023082E2AtanDown * q11EdgeS001G023082E2AtanDown) = N3.frac (837600228332236788769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G023082E2AtanDown ^ 2) = (q11EdgeS001G023082E2AtanDown * q11EdgeS001G023082E2AtanDown) := pow_two q11EdgeS001G023082E2AtanDown
  have hBridge8 : (q11EdgeS001G023082E2AtanDown ^ 2) = N3.frac (837600228332236788769) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G023082E2AtanDown ^ 2)) = N3.frac (-837600228332236788769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (837600228332236788769) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G023082E2AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G023082E2AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-837600228332236788769 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G023082E2AtanDown ^ 2)) * q11EdgeS001G023082E2AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G023082E2AtanDown ^ 2)) * q11EdgeS001G023082E2AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G023082E2AtanDown ^ 2)) * q11EdgeS001G023082E2AtanH6)) = q11EdgeS001G023082E2AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G023082E2AtanDown ^ 2) 5 0 q11EdgeS001G023082E2AtanH6 q11EdgeS001G023082E2AtanH5 q11EdgeS001G023082E2AtanH6_exact hBridge33
private theorem root158SharedFracBridge_78f80151b71cec51 : q11EdgeS001G023082E2AtanH4 = N3.frac (13290645613705930790669015) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G023082E2AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G023082E2AtanH4_exact : hsum (-q11EdgeS001G023082E2AtanDown ^ 2) 4 2 = q11EdgeS001G023082E2AtanH4 := by
  have hBridge1 : q11EdgeS001G023082E2AtanDown = N3.frac (28941323887) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (28941323887 : Int) * (28941323887 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (837600228332236788769 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G023082E2AtanDown * q11EdgeS001G023082E2AtanDown) = N3.frac (837600228332236788769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G023082E2AtanDown ^ 2) = (q11EdgeS001G023082E2AtanDown * q11EdgeS001G023082E2AtanDown) := pow_two q11EdgeS001G023082E2AtanDown
  have hBridge8 : (q11EdgeS001G023082E2AtanDown ^ 2) = N3.frac (837600228332236788769) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G023082E2AtanDown ^ 2)) = N3.frac (-837600228332236788769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (837600228332236788769) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G023082E2AtanH4 = N3.frac (13290645613705930790669015) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_78f80151b71cec51
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G023082E2AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-837600228332236788769 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-837600228332236788769 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G023082E2AtanDown ^ 2)) * q11EdgeS001G023082E2AtanH5) = N3.frac (-837600228332236788769) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-837600228332236788769 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13290645613705930790669015 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G023082E2AtanDown ^ 2)) * q11EdgeS001G023082E2AtanH5)) = N3.frac (13290645613705930790669015) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13290645613705930790669015 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13290645613705930790669015 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G023082E2AtanDown ^ 2)) * q11EdgeS001G023082E2AtanH5)) = q11EdgeS001G023082E2AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G023082E2AtanDown ^ 2) 4 1 q11EdgeS001G023082E2AtanH5 q11EdgeS001G023082E2AtanH4 q11EdgeS001G023082E2AtanH5_exact hBridge33
private theorem root158SharedFracBridge_7569abed7f7fbd6c : q11EdgeS001G023082E2AtanH3 = N3.frac (144610736361154328399342731152360596763088083706879) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G023082E2AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G023082E2AtanH3_exact : hsum (-q11EdgeS001G023082E2AtanDown ^ 2) 3 3 = q11EdgeS001G023082E2AtanH3 := by
  have hBridge1 : q11EdgeS001G023082E2AtanDown = N3.frac (28941323887) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (28941323887 : Int) * (28941323887 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (837600228332236788769 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G023082E2AtanDown * q11EdgeS001G023082E2AtanDown) = N3.frac (837600228332236788769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G023082E2AtanDown ^ 2) = (q11EdgeS001G023082E2AtanDown * q11EdgeS001G023082E2AtanDown) := pow_two q11EdgeS001G023082E2AtanDown
  have hBridge8 : (q11EdgeS001G023082E2AtanDown ^ 2) = N3.frac (837600228332236788769) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G023082E2AtanDown ^ 2)) = N3.frac (-837600228332236788769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (837600228332236788769) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G023082E2AtanH3 = N3.frac (144610736361154328399342731152360596763088083706879) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_7569abed7f7fbd6c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G023082E2AtanH4 = N3.frac (13290645613705930790669015) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_78f80151b71cec51
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-837600228332236788769 : Int) * (13290645613705930790669015 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-11132247800722928974581040935917454692748292535 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G023082E2AtanDown ^ 2)) * q11EdgeS001G023082E2AtanH4) = N3.frac (-11132247800722928974581040935917454692748292535) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-11132247800722928974581040935917454692748292535 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144610736361154328399342731152360596763088083706879 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G023082E2AtanDown ^ 2)) * q11EdgeS001G023082E2AtanH4)) = N3.frac (144610736361154328399342731152360596763088083706879) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144610736361154328399342731152360596763088083706879 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144610736361154328399342731152360596763088083706879 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G023082E2AtanDown ^ 2)) * q11EdgeS001G023082E2AtanH4)) = q11EdgeS001G023082E2AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G023082E2AtanDown ^ 2) 3 2 q11EdgeS001G023082E2AtanH4 q11EdgeS001G023082E2AtanH3 q11EdgeS001G023082E2AtanH4_exact hBridge33
private theorem root158SharedFracBridge_540d07357e8e9e1b : q11EdgeS001G023082E2AtanH2 = N3.frac (174831340851777623084117433484288374190181419344658089842345388678801327859) (((495 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G023082E2AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G023082E2AtanH2_exact : hsum (-q11EdgeS001G023082E2AtanDown ^ 2) 2 4 = q11EdgeS001G023082E2AtanH2 := by
  have hBridge1 : q11EdgeS001G023082E2AtanDown = N3.frac (28941323887) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (28941323887 : Int) * (28941323887 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (837600228332236788769 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G023082E2AtanDown * q11EdgeS001G023082E2AtanDown) = N3.frac (837600228332236788769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G023082E2AtanDown ^ 2) = (q11EdgeS001G023082E2AtanDown * q11EdgeS001G023082E2AtanDown) := pow_two q11EdgeS001G023082E2AtanDown
  have hBridge8 : (q11EdgeS001G023082E2AtanDown ^ 2) = N3.frac (837600228332236788769) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G023082E2AtanDown ^ 2)) = N3.frac (-837600228332236788769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (837600228332236788769) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G023082E2AtanH2 = N3.frac (174831340851777623084117433484288374190181419344658089842345388678801327859) (((495 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_540d07357e8e9e1b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G023082E2AtanH3 = N3.frac (144610736361154328399342731152360596763088083706879) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_7569abed7f7fbd6c
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((99 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-837600228332236788769 : Int) * (144610736361154328399342731152360596763088083706879 : Int) * (((99 * 2 ^ 240 : Nat) : Int) : Int) = (-17303712256485108925803817852111775347897289205637402338725049833605993 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G023082E2AtanDown ^ 2)) * q11EdgeS001G023082E2AtanH3) = N3.frac (-17303712256485108925803817852111775347897289205637402338725049833605993) (((99 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 240 : Nat) : Int) + (-17303712256485108925803817852111775347897289205637402338725049833605993 : Int) * 5) * (((495 * 2 ^ 240 : Nat) : Int) : Int) = (174831340851777623084117433484288374190181419344658089842345388678801327859 : Int) * 5 * ((99 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G023082E2AtanDown ^ 2)) * q11EdgeS001G023082E2AtanH3)) = N3.frac (174831340851777623084117433484288374190181419344658089842345388678801327859) (((495 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (174831340851777623084117433484288374190181419344658089842345388678801327859 : Int) * ((495 * 2 ^ 240 : Nat) : Int) = (174831340851777623084117433484288374190181419344658089842345388678801327859 : Int) * ((495 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G023082E2AtanDown ^ 2)) * q11EdgeS001G023082E2AtanH3)) = q11EdgeS001G023082E2AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G023082E2AtanDown ^ 2) 2 3 q11EdgeS001G023082E2AtanH3 q11EdgeS001G023082E2AtanH2 q11EdgeS001G023082E2AtanH3_exact hBridge33
private theorem root158SharedFracBridge_f35e8776710eb76c : q11EdgeS001G023082E2AtanH1 = N3.frac (352291422155933083540617253609812125310739490992387152078975272528850663813414269481184737046519469) (((495 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G023082E2AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G023082E2AtanH1_exact : hsum (-q11EdgeS001G023082E2AtanDown ^ 2) 1 5 = q11EdgeS001G023082E2AtanH1 := by
  have hBridge1 : q11EdgeS001G023082E2AtanDown = N3.frac (28941323887) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (28941323887 : Int) * (28941323887 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (837600228332236788769 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G023082E2AtanDown * q11EdgeS001G023082E2AtanDown) = N3.frac (837600228332236788769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G023082E2AtanDown ^ 2) = (q11EdgeS001G023082E2AtanDown * q11EdgeS001G023082E2AtanDown) := pow_two q11EdgeS001G023082E2AtanDown
  have hBridge8 : (q11EdgeS001G023082E2AtanDown ^ 2) = N3.frac (837600228332236788769) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G023082E2AtanDown ^ 2)) = N3.frac (-837600228332236788769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (837600228332236788769) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G023082E2AtanH1 = N3.frac (352291422155933083540617253609812125310739490992387152078975272528850663813414269481184737046519469) (((495 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_f35e8776710eb76c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G023082E2AtanH2 = N3.frac (174831340851777623084117433484288374190181419344658089842345388678801327859) (((495 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_540d07357e8e9e1b
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt22 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt23 : (-837600228332236788769 : Int) * (174831340851777623084117433484288374190181419344658089842345388678801327859 : Int) * (((495 * 2 ^ 320 : Nat) : Int) : Int) = (-146438771017080054561327908163973598706755196460554962286592761815590940391421272604007298015571 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((495 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G023082E2AtanDown ^ 2)) * q11EdgeS001G023082E2AtanH2) = N3.frac (-146438771017080054561327908163973598706755196460554962286592761815590940391421272604007298015571) (((495 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt27 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((495 * 2 ^ 320 : Nat) : Int) + (-146438771017080054561327908163973598706755196460554962286592761815590940391421272604007298015571 : Int) * 3) * (((495 * 2 ^ 320 : Nat) : Int) : Int) = (352291422155933083540617253609812125310739490992387152078975272528850663813414269481184737046519469 : Int) * 3 * ((495 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G023082E2AtanDown ^ 2)) * q11EdgeS001G023082E2AtanH2)) = N3.frac (352291422155933083540617253609812125310739490992387152078975272528850663813414269481184737046519469) (((495 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (352291422155933083540617253609812125310739490992387152078975272528850663813414269481184737046519469 : Int) * ((495 * 2 ^ 320 : Nat) : Int) = (352291422155933083540617253609812125310739490992387152078975272528850663813414269481184737046519469 : Int) * ((495 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G023082E2AtanDown ^ 2)) * q11EdgeS001G023082E2AtanH2)) = q11EdgeS001G023082E2AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G023082E2AtanDown ^ 2) 1 4 q11EdgeS001G023082E2AtanH2 q11EdgeS001G023082E2AtanH1 q11EdgeS001G023082E2AtanH2_exact hBridge33
private theorem root158SharedFracBridge_ed9b44a5a3842cfb : q11EdgeS001G023082E2AtanH0 = N3.frac (1277918610277382453906545674736150182448887487428139172311574736816911713458923182233646833347529630990229239896761210177459) (((495 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G023082E2AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G023082E2AtanH0_exact : hsum (-q11EdgeS001G023082E2AtanDown ^ 2) 0 6 = q11EdgeS001G023082E2AtanH0 := by
  have hBridge1 : q11EdgeS001G023082E2AtanDown = N3.frac (28941323887) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (28941323887 : Int) * (28941323887 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (837600228332236788769 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G023082E2AtanDown * q11EdgeS001G023082E2AtanDown) = N3.frac (837600228332236788769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G023082E2AtanDown ^ 2) = (q11EdgeS001G023082E2AtanDown * q11EdgeS001G023082E2AtanDown) := pow_two q11EdgeS001G023082E2AtanDown
  have hBridge8 : (q11EdgeS001G023082E2AtanDown ^ 2) = N3.frac (837600228332236788769) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G023082E2AtanDown ^ 2)) = N3.frac (-837600228332236788769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (837600228332236788769) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G023082E2AtanH0 = N3.frac (1277918610277382453906545674736150182448887487428139172311574736816911713458923182233646833347529630990229239896761210177459) (((495 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_ed9b44a5a3842cfb
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G023082E2AtanH1 = N3.frac (352291422155933083540617253609812125310739490992387152078975272528850663813414269481184737046519469) (((495 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_f35e8776710eb76c
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt22 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt23 : (-837600228332236788769 : Int) * (352291422155933083540617253609812125310739490992387152078975272528850663813414269481184737046519469 : Int) * (((495 * 2 ^ 400 : Nat) : Int) : Int) = (-295079375637297973134315405340695344316880022326466539601644670708859439413209108027616526138595570542830229748799043661 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((495 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G023082E2AtanDown ^ 2)) * q11EdgeS001G023082E2AtanH1) = N3.frac (-295079375637297973134315405340695344316880022326466539601644670708859439413209108027616526138595570542830229748799043661) (((495 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt27 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((495 * 2 ^ 400 : Nat) : Int) + (-295079375637297973134315405340695344316880022326466539601644670708859439413209108027616526138595570542830229748799043661 : Int) * 1) * (((495 * 2 ^ 400 : Nat) : Int) : Int) = (1277918610277382453906545674736150182448887487428139172311574736816911713458923182233646833347529630990229239896761210177459 : Int) * 1 * ((495 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G023082E2AtanDown ^ 2)) * q11EdgeS001G023082E2AtanH1)) = N3.frac (1277918610277382453906545674736150182448887487428139172311574736816911713458923182233646833347529630990229239896761210177459) (((495 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (1277918610277382453906545674736150182448887487428139172311574736816911713458923182233646833347529630990229239896761210177459 : Int) * ((495 * 2 ^ 400 : Nat) : Int) = (1277918610277382453906545674736150182448887487428139172311574736816911713458923182233646833347529630990229239896761210177459 : Int) * ((495 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G023082E2AtanDown ^ 2)) * q11EdgeS001G023082E2AtanH1)) = q11EdgeS001G023082E2AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G023082E2AtanDown ^ 2) 0 5 q11EdgeS001G023082E2AtanH1 q11EdgeS001G023082E2AtanH0 q11EdgeS001G023082E2AtanH1_exact hBridge33
theorem q11EdgeS001G023082E2AtanP0_exact : (q11EdgeS001G023082E2AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G023082E2AtanP0 := by
  have hBridge1 : q11EdgeS001G023082E2AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G023082E2AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_4568d310ef7c3a33 : q11EdgeS001G023082E2AtanP1 = N3.frac (837600228332236788769) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G023082E2AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G023082E2AtanP1_exact : (q11EdgeS001G023082E2AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G023082E2AtanP1 := by
  have hBridge1 : q11EdgeS001G023082E2AtanP1 = N3.frac (837600228332236788769) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_4568d310ef7c3a33
  have hBridge2 : q11EdgeS001G023082E2AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G023082E2AtanDown = N3.frac (28941323887) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (28941323887 : Int) * (28941323887 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (837600228332236788769 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G023082E2AtanDown * q11EdgeS001G023082E2AtanDown) = N3.frac (837600228332236788769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G023082E2AtanDown ^ 2) = (q11EdgeS001G023082E2AtanDown * q11EdgeS001G023082E2AtanDown) := pow_two q11EdgeS001G023082E2AtanDown
  have hBridge10 : (q11EdgeS001G023082E2AtanDown ^ 2) = N3.frac (837600228332236788769) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (837600228332236788769 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (837600228332236788769 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G023082E2AtanP0 * (q11EdgeS001G023082E2AtanDown ^ 2)) = N3.frac (837600228332236788769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (837600228332236788769 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (837600228332236788769 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G023082E2AtanP0 * (q11EdgeS001G023082E2AtanDown ^ 2)) = q11EdgeS001G023082E2AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G023082E2AtanDown ^ 2) 0 q11EdgeS001G023082E2AtanP0 q11EdgeS001G023082E2AtanP1 q11EdgeS001G023082E2AtanP0_exact hBridge19
private theorem root158SharedFracBridge_319fa3fe8242ed24 : q11EdgeS001G023082E2AtanP2 = N3.frac (701574142502215204156185762475537124535361) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G023082E2AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G023082E2AtanP2_exact : (q11EdgeS001G023082E2AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G023082E2AtanP2 := by
  have hBridge1 : q11EdgeS001G023082E2AtanP2 = N3.frac (701574142502215204156185762475537124535361) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_319fa3fe8242ed24
  have hBridge2 : q11EdgeS001G023082E2AtanP1 = N3.frac (837600228332236788769) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_4568d310ef7c3a33
  have hBridge3 : q11EdgeS001G023082E2AtanDown = N3.frac (28941323887) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (28941323887 : Int) * (28941323887 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (837600228332236788769 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G023082E2AtanDown * q11EdgeS001G023082E2AtanDown) = N3.frac (837600228332236788769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G023082E2AtanDown ^ 2) = (q11EdgeS001G023082E2AtanDown * q11EdgeS001G023082E2AtanDown) := pow_two q11EdgeS001G023082E2AtanDown
  have hBridge10 : (q11EdgeS001G023082E2AtanDown ^ 2) = N3.frac (837600228332236788769) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (837600228332236788769 : Int) * (837600228332236788769 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (701574142502215204156185762475537124535361 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G023082E2AtanP1 * (q11EdgeS001G023082E2AtanDown ^ 2)) = N3.frac (701574142502215204156185762475537124535361) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (701574142502215204156185762475537124535361 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (701574142502215204156185762475537124535361 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G023082E2AtanP1 * (q11EdgeS001G023082E2AtanDown ^ 2)) = q11EdgeS001G023082E2AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G023082E2AtanDown ^ 2) 1 q11EdgeS001G023082E2AtanP1 q11EdgeS001G023082E2AtanP2 q11EdgeS001G023082E2AtanP1_exact hBridge19
private theorem root158SharedFracBridge_4348d3cc60b5737e : q11EdgeS001G023082E2AtanP3 = N3.frac (587638661951848685694588520157682639985593001836380379828160609) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G023082E2AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G023082E2AtanP3_exact : (q11EdgeS001G023082E2AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G023082E2AtanP3 := by
  have hBridge1 : q11EdgeS001G023082E2AtanP3 = N3.frac (587638661951848685694588520157682639985593001836380379828160609) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_4348d3cc60b5737e
  have hBridge2 : q11EdgeS001G023082E2AtanP2 = N3.frac (701574142502215204156185762475537124535361) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_319fa3fe8242ed24
  have hBridge3 : q11EdgeS001G023082E2AtanDown = N3.frac (28941323887) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (28941323887 : Int) * (28941323887 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (837600228332236788769 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G023082E2AtanDown * q11EdgeS001G023082E2AtanDown) = N3.frac (837600228332236788769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G023082E2AtanDown ^ 2) = (q11EdgeS001G023082E2AtanDown * q11EdgeS001G023082E2AtanDown) := pow_two q11EdgeS001G023082E2AtanDown
  have hBridge10 : (q11EdgeS001G023082E2AtanDown ^ 2) = N3.frac (837600228332236788769) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (701574142502215204156185762475537124535361 : Int) * (837600228332236788769 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (587638661951848685694588520157682639985593001836380379828160609 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G023082E2AtanP2 * (q11EdgeS001G023082E2AtanDown ^ 2)) = N3.frac (587638661951848685694588520157682639985593001836380379828160609) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (587638661951848685694588520157682639985593001836380379828160609 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (587638661951848685694588520157682639985593001836380379828160609 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G023082E2AtanP2 * (q11EdgeS001G023082E2AtanDown ^ 2)) = q11EdgeS001G023082E2AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G023082E2AtanDown ^ 2) 2 q11EdgeS001G023082E2AtanP2 q11EdgeS001G023082E2AtanP3 q11EdgeS001G023082E2AtanP2_exact hBridge19
private theorem root158SharedFracBridge_2b2f1cf323c89d04 : q11EdgeS001G023082E2AtanP4 = N3.frac (492206277427718566162681831888420853421574920886788360193112064271523436770139400321) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G023082E2AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G023082E2AtanP4_exact : (q11EdgeS001G023082E2AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G023082E2AtanP4 := by
  have hBridge1 : q11EdgeS001G023082E2AtanP4 = N3.frac (492206277427718566162681831888420853421574920886788360193112064271523436770139400321) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_2b2f1cf323c89d04
  have hBridge2 : q11EdgeS001G023082E2AtanP3 = N3.frac (587638661951848685694588520157682639985593001836380379828160609) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_4348d3cc60b5737e
  have hBridge3 : q11EdgeS001G023082E2AtanDown = N3.frac (28941323887) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (28941323887 : Int) * (28941323887 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (837600228332236788769 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G023082E2AtanDown * q11EdgeS001G023082E2AtanDown) = N3.frac (837600228332236788769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G023082E2AtanDown ^ 2) = (q11EdgeS001G023082E2AtanDown * q11EdgeS001G023082E2AtanDown) := pow_two q11EdgeS001G023082E2AtanDown
  have hBridge10 : (q11EdgeS001G023082E2AtanDown ^ 2) = N3.frac (837600228332236788769) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (587638661951848685694588520157682639985593001836380379828160609 : Int) * (837600228332236788769 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (492206277427718566162681831888420853421574920886788360193112064271523436770139400321 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G023082E2AtanP3 * (q11EdgeS001G023082E2AtanDown ^ 2)) = N3.frac (492206277427718566162681831888420853421574920886788360193112064271523436770139400321) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (492206277427718566162681831888420853421574920886788360193112064271523436770139400321 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (492206277427718566162681831888420853421574920886788360193112064271523436770139400321 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G023082E2AtanP3 * (q11EdgeS001G023082E2AtanDown ^ 2)) = q11EdgeS001G023082E2AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G023082E2AtanDown ^ 2) 3 q11EdgeS001G023082E2AtanP3 q11EdgeS001G023082E2AtanP4 q11EdgeS001G023082E2AtanP3_exact hBridge19
private theorem root158SharedFracBridge_30b0195e3ee0b096 : q11EdgeS001G023082E2AtanP5 = N3.frac (412272090360017357562224133412969452057532981309054390583468579651665545492136029224686604739132407794849) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G023082E2AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G023082E2AtanP5_exact : (q11EdgeS001G023082E2AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G023082E2AtanP5 := by
  have hBridge1 : q11EdgeS001G023082E2AtanP5 = N3.frac (412272090360017357562224133412969452057532981309054390583468579651665545492136029224686604739132407794849) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_30b0195e3ee0b096
  have hBridge2 : q11EdgeS001G023082E2AtanP4 = N3.frac (492206277427718566162681831888420853421574920886788360193112064271523436770139400321) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_2b2f1cf323c89d04
  have hBridge3 : q11EdgeS001G023082E2AtanDown = N3.frac (28941323887) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (28941323887 : Int) * (28941323887 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (837600228332236788769 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G023082E2AtanDown * q11EdgeS001G023082E2AtanDown) = N3.frac (837600228332236788769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G023082E2AtanDown ^ 2) = (q11EdgeS001G023082E2AtanDown * q11EdgeS001G023082E2AtanDown) := pow_two q11EdgeS001G023082E2AtanDown
  have hBridge10 : (q11EdgeS001G023082E2AtanDown ^ 2) = N3.frac (837600228332236788769) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (492206277427718566162681831888420853421574920886788360193112064271523436770139400321 : Int) * (837600228332236788769 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (412272090360017357562224133412969452057532981309054390583468579651665545492136029224686604739132407794849 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G023082E2AtanP4 * (q11EdgeS001G023082E2AtanDown ^ 2)) = N3.frac (412272090360017357562224133412969452057532981309054390583468579651665545492136029224686604739132407794849) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (412272090360017357562224133412969452057532981309054390583468579651665545492136029224686604739132407794849 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (412272090360017357562224133412969452057532981309054390583468579651665545492136029224686604739132407794849 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G023082E2AtanP4 * (q11EdgeS001G023082E2AtanDown ^ 2)) = q11EdgeS001G023082E2AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G023082E2AtanDown ^ 2) 4 q11EdgeS001G023082E2AtanP4 q11EdgeS001G023082E2AtanP5 q11EdgeS001G023082E2AtanP4_exact hBridge19
private theorem root158SharedFracBridge_3f1e2db98529e700 : q11EdgeS001G023082E2AtanP6 = N3.frac (345319197020559096178371626321379835386983501150271953563541464018483094645036367722318121450179799630093427742431616299250881) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS001G023082E2AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G023082E2AtanP6_exact : (q11EdgeS001G023082E2AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G023082E2AtanP6 := by
  have hBridge1 : q11EdgeS001G023082E2AtanP6 = N3.frac (345319197020559096178371626321379835386983501150271953563541464018483094645036367722318121450179799630093427742431616299250881) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_3f1e2db98529e700
  have hBridge2 : q11EdgeS001G023082E2AtanP5 = N3.frac (412272090360017357562224133412969452057532981309054390583468579651665545492136029224686604739132407794849) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_30b0195e3ee0b096
  have hBridge3 : q11EdgeS001G023082E2AtanDown = N3.frac (28941323887) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (28941323887 : Int) * (28941323887 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (837600228332236788769 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G023082E2AtanDown * q11EdgeS001G023082E2AtanDown) = N3.frac (837600228332236788769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G023082E2AtanDown ^ 2) = (q11EdgeS001G023082E2AtanDown * q11EdgeS001G023082E2AtanDown) := pow_two q11EdgeS001G023082E2AtanDown
  have hBridge10 : (q11EdgeS001G023082E2AtanDown ^ 2) = N3.frac (837600228332236788769) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (412272090360017357562224133412969452057532981309054390583468579651665545492136029224686604739132407794849 : Int) * (837600228332236788769 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (345319197020559096178371626321379835386983501150271953563541464018483094645036367722318121450179799630093427742431616299250881 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G023082E2AtanP5 * (q11EdgeS001G023082E2AtanDown ^ 2)) = N3.frac (345319197020559096178371626321379835386983501150271953563541464018483094645036367722318121450179799630093427742431616299250881) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (345319197020559096178371626321379835386983501150271953563541464018483094645036367722318121450179799630093427742431616299250881 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (345319197020559096178371626321379835386983501150271953563541464018483094645036367722318121450179799630093427742431616299250881 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G023082E2AtanP5 * (q11EdgeS001G023082E2AtanDown ^ 2)) = q11EdgeS001G023082E2AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G023082E2AtanDown ^ 2) 5 q11EdgeS001G023082E2AtanP5 q11EdgeS001G023082E2AtanP6 q11EdgeS001G023082E2AtanP5_exact hBridge19
def q11EdgeS001G023082E2AtanSeries : QI := ⟨((581252178689804617566625373608786901406788477264797094388861429316399631133505930418064468946332312660044956169704049063973147807706370352612178923842026171039 : Rat) / (6435 * 2 ^ 520)), ((581252178709893069497802838395844538118826517232291131723909097827986411258247728128833605750396994520252711823143200524063903143558685250171271821654186956129 : Rat) / (6435 * 2 ^ 520))⟩
def q11EdgeS001G023082E2AtanShifted : QI := ⟨((571462162618949999982097666279343458139223416098173260221008918869473375124336962310854950794550087605858433071629758022677223539849397724811234413724520147282092798834397807 : Rat) / (613689422607421875 * 2 ^ 520)), ((571462162620865784052623068131951004967297544402614979532549187258985337102695724105005122760075581089937453280093008327983625469671985140413725114502559830435618520580205969 : Rat) / (613689422607421875 * 2 ^ 520))⟩
def q11EdgeS001G023082E2AtanPositive : QI := ⟨((2737305405730633777372086735848820203165478571873374528737134002265674256352261654839081441197051183408159236148171719444906262453146885632029670882442432190062227155440652911 : Rat) / (613689422607421875 * 2 ^ 520)), ((2737305405732549561453144271982333586460320138027359048320931316438329779290782906610080923652508717272575177878693566375845642289149897576104318106156858125364837414705278353 : Rat) / (613689422607421875 * 2 ^ 520))⟩
def q11EdgeS001G023082E2AtanValue : QI := ⟨((1428817294815 : Rat) / 1099511627776), ((1428817294817 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_ad8f34c267a86897 : q11EdgeS001G023082E2AtanSeries.lo = N3.frac (581252178689804617566625373608786901406788477264797094388861429316399631133505930418064468946332312660044956169704049063973147807706370352612178923842026171039) (((6435 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G023082E2AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_ce3a92c2a6a0072e : q11EdgeS001G023082E2AtanSeries.hi = N3.frac (581252178709893069497802838395844538118826517232291131723909097827986411258247728128833605750396994520252711823143200524063903143558685250171271821654186956129) (((6435 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G023082E2AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G023082E2AtanSeries_exact : atser q11EdgeS001G023082E2AtanRatio = q11EdgeS001G023082E2AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G023082E2AtanRatio q11EdgeS001G023082E2AtanDown q11EdgeS001G023082E2AtanUp q11EdgeS001G023082E2AtanH0 q11EdgeS001G023082E2AtanP6 q11EdgeS001G023082E2AtanSeries
    q11EdgeS001G023082E2AtanDown_exact q11EdgeS001G023082E2AtanUp_exact q11EdgeS001G023082E2AtanH0_exact q11EdgeS001G023082E2AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G023082E2AtanDown = N3.frac (28941323887) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G023082E2AtanUp = N3.frac (1808832743) (68719476736) := rfl
  have hBridge6 : q11EdgeS001G023082E2AtanH0 = N3.frac (1277918610277382453906545674736150182448887487428139172311574736816911713458923182233646833347529630990229239896761210177459) (((495 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_ed9b44a5a3842cfb
  have hBridge7 : q11EdgeS001G023082E2AtanP6 = N3.frac (345319197020559096178371626321379835386983501150271953563541464018483094645036367722318121450179799630093427742431616299250881) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_3f1e2db98529e700
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (28941323887 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 28941323887 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS001G023082E2AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt14 : (((495 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt15 : (28941323887 : Int) * (1277918610277382453906545674736150182448887487428139172311574736816911713458923182233646833347529630990229239896761210177459 : Int) * (((495 * 2 ^ 440 : Nat) : Int) : Int) = (36984656401262652509080186801897875697727395596479416423581386937225025318298832887276697113082767481817816964229988626043921665663133 : Int) * 1099511627776 * ((495 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G023082E2AtanDown * q11EdgeS001G023082E2AtanH0) = N3.frac (36984656401262652509080186801897875697727395596479416423581386937225025318298832887276697113082767481817816964229988626043921665663133) (((495 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (28941323887 : Int) * (345319197020559096178371626321379835386983501150271953563541464018483094645036367722318121450179799630093427742431616299250881 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (9993994725370766200322237161617988168685433490715257666214677344913075796556072815145641231339055715479296684363744620265528062491094447 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS001G023082E2AtanDown * q11EdgeS001G023082E2AtanP6) = N3.frac (9993994725370766200322237161617988168685433490715257666214677344913075796556072815145641231339055715479296684363744620265528062491094447) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (9993994725370766200322237161617988168685433490715257666214677344913075796556072815145641231339055715479296684363744620265528062491094447 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (9993994725370766200322237161617988168685433490715257666214677344913075796556072815145641231339055715479296684363744620265528062491094447 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS001G023082E2AtanDown * q11EdgeS001G023082E2AtanP6) / (13 : Rat)) = N3.frac (9993994725370766200322237161617988168685433490715257666214677344913075796556072815145641231339055715479296684363744620265528062491094447) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((495 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt32 : ((36984656401262652509080186801897875697727395596479416423581386937225025318298832887276697113082767481817816964229988626043921665663133 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (9993994725370766200322237161617988168685433490715257666214677344913075796556072815145641231339055715479296684363744620265528062491094447 : Int) * ((495 * 2 ^ 440 : Nat) : Int)) * (((6435 * 2 ^ 520 : Nat) : Int) : Int) = (581252178689804617566625373608786901406788477264797094388861429316399631133505930418064468946332312660044956169704049063973147807706370352612178923842026171039 : Int) * ((495 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS001G023082E2AtanDown * q11EdgeS001G023082E2AtanH0) - ((q11EdgeS001G023082E2AtanDown * q11EdgeS001G023082E2AtanP6) / (13 : Rat))) = N3.frac (581252178689804617566625373608786901406788477264797094388861429316399631133505930418064468946332312660044956169704049063973147807706370352612178923842026171039) (((6435 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((495 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt37 : ((36984656401262652509080186801897875697727395596479416423581386937225025318298832887276697113082767481817816964229988626043921665663133 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (9993994725370766200322237161617988168685433490715257666214677344913075796556072815145641231339055715479296684363744620265528062491094447 : Int) * ((495 * 2 ^ 440 : Nat) : Int)) * (((6435 * 2 ^ 520 : Nat) : Int) : Int) = (581252178689804617576519428386903959945107492054798902675860008472207736223058460989528413984922824747039140988729714222297651525226477526675051705708209673569 : Int) * ((495 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS001G023082E2AtanDown * q11EdgeS001G023082E2AtanH0) + ((q11EdgeS001G023082E2AtanDown * q11EdgeS001G023082E2AtanP6) / (13 : Rat))) = N3.frac (581252178689804617576519428386903959945107492054798902675860008472207736223058460989528413984922824747039140988729714222297651525226477526675051705708209673569) (((6435 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1808832743 : Int) * 1099511627776 - (28941323887 : Int) * 68719476736) * (1099511627776 : Int) = (1 : Int) * 68719476736 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS001G023082E2AtanUp - q11EdgeS001G023082E2AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt47 : ((581252178689804617576519428386903959945107492054798902675860008472207736223058460989528413984922824747039140988729714222297651525226477526675051705708209673569 : Int) * 1099511627776 + (1 : Int) * ((6435 * 2 ^ 520 : Nat) : Int)) * (((6435 * 2 ^ 520 : Nat) : Int) : Int) = (581252178709893069497802838395844538118826517232291131723909097827986411258247728128833605750396994520252711823143200524063903143558685250171271821654186956129 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS001G023082E2AtanDown * q11EdgeS001G023082E2AtanH0) + ((q11EdgeS001G023082E2AtanDown * q11EdgeS001G023082E2AtanP6) / (13 : Rat))) + (q11EdgeS001G023082E2AtanUp - q11EdgeS001G023082E2AtanDown)) = N3.frac (581252178709893069497802838395844538118826517232291131723909097827986411258247728128833605750396994520252711823143200524063903143558685250171271821654186956129) (((6435 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS001G023082E2AtanSeries.lo = N3.frac (581252178689804617566625373608786901406788477264797094388861429316399631133505930418064468946332312660044956169704049063973147807706370352612178923842026171039) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ad8f34c267a86897
  have hBridge52 : q11EdgeS001G023082E2AtanSeries.hi = N3.frac (581252178709893069497802838395844538118826517232291131723909097827986411258247728128833605750396994520252711823143200524063903143558685250171271821654186956129) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ce3a92c2a6a0072e
  have hInt53 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt54 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt55 : (581252178689804617566625373608786901406788477264797094388861429316399631133505930418064468946332312660044956169704049063973147807706370352612178923842026171039 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) = (581252178689804617566625373608786901406788477264797094388861429316399631133505930418064468946332312660044956169704049063973147807706370352612178923842026171039 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS001G023082E2AtanDown * q11EdgeS001G023082E2AtanH0) - ((q11EdgeS001G023082E2AtanDown * q11EdgeS001G023082E2AtanP6) / (13 : Rat))) = q11EdgeS001G023082E2AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt58 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt59 : (581252178709893069497802838395844538118826517232291131723909097827986411258247728128833605750396994520252711823143200524063903143558685250171271821654186956129 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) = (581252178709893069497802838395844538118826517232291131723909097827986411258247728128833605750396994520252711823143200524063903143558685250171271821654186956129 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS001G023082E2AtanDown * q11EdgeS001G023082E2AtanH0) + ((q11EdgeS001G023082E2AtanDown * q11EdgeS001G023082E2AtanP6) / (13 : Rat))) + (q11EdgeS001G023082E2AtanUp - q11EdgeS001G023082E2AtanDown)) = q11EdgeS001G023082E2AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_074f77c509db9d80 : q11EdgeS001G023082E2AtanShifted.lo = N3.frac (571462162618949999982097666279343458139223416098173260221008918869473375124336962310854950794550087605858433071629758022677223539849397724811234413724520147282092798834397807) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G023082E2AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_19e4dfbc635fb4c5 : q11EdgeS001G023082E2AtanShifted.hi = N3.frac (571462162620865784052623068131951004967297544402614979532549187258985337102695724105005122760075581089937453280093008327983625469671985140413725114502559830435618520580205969) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G023082E2AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G023082E2AtanShifted_exact : atanS q11EdgeS001G023082E2AtanReduced = q11EdgeS001G023082E2AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G023082E2AtanReduced q11EdgeS001G023082E2AtanRatio q11EdgeS001G023082E2AtanIndex q11EdgeS001G023082E2AtanSeries q11EdgeS001G023082E2AtanShifted
    q11EdgeS001G023082E2AtanIndex_exact q11EdgeS001G023082E2AtanRatio_exact q11EdgeS001G023082E2AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS001G023082E2AtanSeries.lo = N3.frac (581252178689804617566625373608786901406788477264797094388861429316399631133505930418064468946332312660044956169704049063973147807706370352612178923842026171039) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ad8f34c267a86897
  have hBridge9 : q11EdgeS001G023082E2AtanSeries.hi = N3.frac (581252178709893069497802838395844538118826517232291131723909097827986411258247728128833605750396994520252711823143200524063903143558685250171271821654186956129) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ce3a92c2a6a0072e
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt12 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt13 : ((244978663126864154172 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) + (581252178689804617566625373608786901406788477264797094388861429316399631133505930418064468946332312660044956169704049063973147807706370352612178923842026171039 : Int) * 1000000000000000000000) * (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) = (571462162618949999982097666279343458139223416098173260221008918869473375124336962310854950794550087605858433071629758022677223539849397724811234413724520147282092798834397807 : Int) * 1000000000000000000000 * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS001G023082E2AtanSeries.lo) = N3.frac (571462162618949999982097666279343458139223416098173260221008918869473375124336962310854950794550087605858433071629758022677223539849397724811234413724520147282092798834397807) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt17 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt18 : ((244978663126864154174 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) + (581252178709893069497802838395844538118826517232291131723909097827986411258247728128833605750396994520252711823143200524063903143558685250171271821654186956129 : Int) * 1000000000000000000000) * (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) = (571462162620865784052623068131951004967297544402614979532549187258985337102695724105005122760075581089937453280093008327983625469671985140413725114502559830435618520580205969 : Int) * 1000000000000000000000 * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS001G023082E2AtanSeries.hi) = N3.frac (571462162620865784052623068131951004967297544402614979532549187258985337102695724105005122760075581089937453280093008327983625469671985140413725114502559830435618520580205969) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS001G023082E2AtanShifted.lo = N3.frac (571462162618949999982097666279343458139223416098173260221008918869473375124336962310854950794550087605858433071629758022677223539849397724811234413724520147282092798834397807) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_074f77c509db9d80
  have hBridge21 : q11EdgeS001G023082E2AtanShifted.hi = N3.frac (571462162620865784052623068131951004967297544402614979532549187258985337102695724105005122760075581089937453280093008327983625469671985140413725114502559830435618520580205969) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_19e4dfbc635fb4c5
  have hInt22 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt23 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt24 : (571462162618949999982097666279343458139223416098173260221008918869473375124336962310854950794550087605858433071629758022677223539849397724811234413724520147282092798834397807 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) = (571462162618949999982097666279343458139223416098173260221008918869473375124336962310854950794550087605858433071629758022677223539849397724811234413724520147282092798834397807 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS001G023082E2AtanSeries.lo) = q11EdgeS001G023082E2AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt27 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt28 : (571462162620865784052623068131951004967297544402614979532549187258985337102695724105005122760075581089937453280093008327983625469671985140413725114502559830435618520580205969 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) = (571462162620865784052623068131951004967297544402614979532549187258985337102695724105005122760075581089937453280093008327983625469671985140413725114502559830435618520580205969 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS001G023082E2AtanSeries.hi) = q11EdgeS001G023082E2AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS001G023082E2AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_2c37df5125a0610e : q11EdgeS001G023082E2AtanPositive.lo = N3.frac (2737305405730633777372086735848820203165478571873374528737134002265674256352261654839081441197051183408159236148171719444906262453146885632029670882442432190062227155440652911) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G023082E2AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_a408c780d0e314e6 : q11EdgeS001G023082E2AtanPositive.hi = N3.frac (2737305405732549561453144271982333586460320138027359048320931316438329779290782906610080923652508717272575177878693566375845642289149897576104318106156858125364837414705278353) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G023082E2AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G023082E2AtanPositive_exact : atanP q11EdgeS001G023082E2AtanMagnitude = q11EdgeS001G023082E2AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G023082E2AtanMagnitude q11EdgeS001G023082E2AtanReduced q11EdgeS001G023082E2AtanShifted q11EdgeS001G023082E2AtanPositive
    q11EdgeS001G023082E2AtanReduced_exact q11EdgeS001G023082E2AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G023082E2AtanMagnitude = N3.frac (125403594043898828369) (34881305762500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (34881305762500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 34881305762499999999 rfl
  have hInt7 : (1 : Int) * 34881305762500000000 < (125403594043898828369 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 90522288281398828368 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G023082E2AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS001G023082E2AtanShifted.lo = N3.frac (571462162618949999982097666279343458139223416098173260221008918869473375124336962310854950794550087605858433071629758022677223539849397724811234413724520147282092798834397807) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_074f77c509db9d80
  have hBridge24 : q11EdgeS001G023082E2AtanShifted.hi = N3.frac (571462162620865784052623068131951004967297544402614979532549187258985337102695724105005122760075581089937453280093008327983625469671985140413725114502559830435618520580205969) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_19e4dfbc635fb4c5
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt32 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt33 : ((157079632679489661923 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) - (571462162620865784052623068131951004967297544402614979532549187258985337102695724105005122760075581089937453280093008327983625469671985140413725114502559830435618520580205969 : Int) * 100000000000000000000) * (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) = (2737305405730633777372086735848820203165478571873374528737134002265674256352261654839081441197051183408159236148171719444906262453146885632029670882442432190062227155440652911 : Int) * 100000000000000000000 * ((613689422607421875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G023082E2AtanShifted.hi) = N3.frac (2737305405730633777372086735848820203165478571873374528737134002265674256352261654839081441197051183408159236148171719444906262453146885632029670882442432190062227155440652911) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt42 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt43 : ((314159265358979323847 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) - (571462162618949999982097666279343458139223416098173260221008918869473375124336962310854950794550087605858433071629758022677223539849397724811234413724520147282092798834397807 : Int) * 200000000000000000000) * (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) = (2737305405732549561453144271982333586460320138027359048320931316438329779290782906610080923652508717272575177878693566375845642289149897576104318106156858125364837414705278353 : Int) * 200000000000000000000 * ((613689422607421875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G023082E2AtanShifted.lo) = N3.frac (2737305405732549561453144271982333586460320138027359048320931316438329779290782906610080923652508717272575177878693566375845642289149897576104318106156858125364837414705278353) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G023082E2AtanPositive.lo = N3.frac (2737305405730633777372086735848820203165478571873374528737134002265674256352261654839081441197051183408159236148171719444906262453146885632029670882442432190062227155440652911) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2c37df5125a0610e
  have hBridge46 : q11EdgeS001G023082E2AtanPositive.hi = N3.frac (2737305405732549561453144271982333586460320138027359048320931316438329779290782906610080923652508717272575177878693566375845642289149897576104318106156858125364837414705278353) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a408c780d0e314e6
  have hInt47 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt48 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt49 : (2737305405730633777372086735848820203165478571873374528737134002265674256352261654839081441197051183408159236148171719444906262453146885632029670882442432190062227155440652911 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) = (2737305405730633777372086735848820203165478571873374528737134002265674256352261654839081441197051183408159236148171719444906262453146885632029670882442432190062227155440652911 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G023082E2AtanShifted.hi) = q11EdgeS001G023082E2AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt52 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt53 : (2737305405732549561453144271982333586460320138027359048320931316438329779290782906610080923652508717272575177878693566375845642289149897576104318106156858125364837414705278353 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) = (2737305405732549561453144271982333586460320138027359048320931316438329779290782906610080923652508717272575177878693566375845642289149897576104318106156858125364837414705278353 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G023082E2AtanShifted.lo) = q11EdgeS001G023082E2AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G023082E2AtanValue_exact : atanI q11EdgeS001G023082E2AtanArgument = q11EdgeS001G023082E2AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G023082E2AtanArgument q11EdgeS001G023082E2AtanMagnitude q11EdgeS001G023082E2AtanPositive q11EdgeS001G023082E2AtanValue
    q11EdgeS001G023082E2AtanMagnitude_exact q11EdgeS001G023082E2AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G023082E2AtanArgument = N3.frac (125403594043898828369) (34881305762500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (34881305762500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 34881305762499999999 rfl
  have hInt7 : (0 : Int) * 34881305762500000000 ≤ (125403594043898828369 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 125403594043898828369 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G023082E2AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G023082E2AtanPositive.lo = N3.frac (2737305405730633777372086735848820203165478571873374528737134002265674256352261654839081441197051183408159236148171719444906262453146885632029670882442432190062227155440652911) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2c37df5125a0610e
  have hBridge10 : q11EdgeS001G023082E2AtanPositive.hi = N3.frac (2737305405732549561453144271982333586460320138027359048320931316438329779290782906610080923652508717272575177878693566375845642289149897576104318106156858125364837414705278353) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a408c780d0e314e6
  have hInt11 : 0 < ((613689422607421875 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt12 : (1428817294815 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) ≤ (2737305405730633777372086735848820203165478571873374528737134002265674256352261654839081441197051183408159236148171719444906262453146885632029670882442432190062227155440652911 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 492749508225043376517860718398842411584658268780514136892415387513474285917117268658496529852529344809658757265950151351022129375560199407453322332539350410422456737842855936 rfl
  have hInt13 : (2737305405730633777372086735848820203165478571873374528737134002265674256352261654839081441197051183408159236148171719444906262453146885632029670882442432190062227155440652911 : Int) * 1099511627776 < ((1428817294815 : Int)+1) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1613677347956123916835626851509717642866750887848198055140082607856387812069290807408887774559189980316936823970134754343409175211717051022363585171224105589577543262157144063 rfl
  have hBridge14 : (rdn q11EdgeS001G023082E2AtanPositive.lo) = N3.frac (1428817294815) 1099511627776 := root129_rdn_cert (1428817294815 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((613689422607421875 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt16 : ((1428817294817 : Int)-1) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) < (2737305405732549561453144271982333586460320138027359048320931316438329779290782906610080923652508717272575177878693566375845642289149897576104318106156858125364837414705278353 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 492749525474795964835610480882538903125956108038136886093266126793620497031472937644778699547425795333105436996932625920214417056568595976844103926740163716188161206206332927 rfl
  have hInt17 : (2737305405732549561453144271982333586460320138027359048320931316438329779290782906610080923652508717272575177878693566375845642289149897576104318106156858125364837414705278353 : Int) * 1099511627776 ≤ (1428817294817 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1613677330706371328517877089026021151325453048590575305939231868576241600954935138422605604864293529793490144239152279774216887530708654452972803577023292283811838793793667072 rfl
  have hBridge18 : (rup q11EdgeS001G023082E2AtanPositive.hi) = N3.frac (1428817294817) 1099511627776 := root129_rup_cert (1428817294817 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G023082E2AtanValue.lo = N3.frac (1428817294815) (1099511627776) := rfl
  have hBridge20 : q11EdgeS001G023082E2AtanValue.hi = N3.frac (1428817294817) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1428817294815 : Int) * 1099511627776 = (1428817294815 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G023082E2AtanPositive.lo) = q11EdgeS001G023082E2AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1428817294817 : Int) * 1099511627776 = (1428817294817 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G023082E2AtanPositive.hi) = q11EdgeS001G023082E2AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G023082E2 : EV := ⟨⟨((-333814024847 : Rat) / 549755813888), ((-333814024729 : Rat) / 549755813888)⟩, ⟨((-1931136773319 : Rat) / 2199023255552), ((-965568386073 : Rat) / 1099511627776)⟩, ⟨((1428817294815 : Rat) / 1099511627776), ((1428817294817 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS001G023082E2AtU_exact : edge q11EdgeS001G023082E2U q11EdgeS001G023082Y = q11EdgeS001G023082E2 := by
  refine q11Edge082_exact q11EdgeS001G023082E2U q11EdgeS001G023082Y q11EdgeS001G023082E2LogArgument q11EdgeS001G023082E2AtanArgument q11EdgeS001G023082E2LogValue q11EdgeS001G023082E2AtanValue q11EdgeS001G023082E2
    q11EdgeS001G023082E2LogArgument_exact q11EdgeS001G023082E2AtanArgument_exact q11EdgeS001G023082E2LogValue_exact q11EdgeS001G023082E2AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G023082E2U = N3.frac (125403594043898828369) (313242445333504405000) := rfl
  have hBridge5 : q11EdgeS001G023082Y = N3.frac (6976261152500000) (62648489066700881) := rfl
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
  have hInt17 : 0 < (313242445333504405000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 313242445333504404999 rfl
  have hInt18 : (0 : Int) * 313242445333504405000 ≤ (125403594043898828369 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 125403594043898828369 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G023082E2U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (62648489066700881 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 62648489066700880 rfl
  have hInt22 : (0 : Int) * 62648489066700881 ≤ (6976261152500000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6976261152500000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G023082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G023082E2LogValue.lo = N3.frac (-1931136773319) (1099511627776) := rfl
  have hBridge25 : q11EdgeS001G023082E2LogValue.hi = N3.frac (-965568386073) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (-1931136773319 : Int) * (2199023255552 : Int) = (-1931136773319 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G023082E2LogValue.lo) = N3.frac (-1931136773319) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (-965568386073 : Int) * (1099511627776 : Int) = (-965568386073 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G023082E2LogValue.hi) = N3.frac (-965568386073) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G023082E2AtanValue.lo = N3.frac (1428817294815) (1099511627776) := rfl
  have hBridge37 : q11EdgeS001G023082E2AtanValue.hi = N3.frac (1428817294817) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((-1931136773319 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-4130160028871 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G023082E2LogValue.lo) - (1 : Rat)) = N3.frac (-4130160028871) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (313242445333504405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (688827421914352247064032706560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (125403594043898828369 : Int) * (-4130160028871 : Int) * (688827421914352247064032706560000 : Int) = (-517936911596876348617912113841399 : Int) * 313242445333504405000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS001G023082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G023082E2LogValue.lo) - (1 : Rat))) = N3.frac (-517936911596876348617912113841399) (688827421914352247064032706560000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (62648489066700881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (2152585693482350772075102208 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (6976261152500000 : Int) * (1428817294815 : Int) * (2152585693482350772075102208 : Int) = (311493830869938255446484375 : Int) * 62648489066700881 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS001G023082Y * q11EdgeS001G023082E2AtanValue.lo) = N3.frac (311493830869938255446484375) (2152585693482350772075102208) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (688827421914352247064032706560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2152585693482350772075102208 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (688827421914352247064032706560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-517936911596876348617912113841399 : Int) * 2152585693482350772075102208 + (311493830869938255446484375 : Int) * 688827421914352247064032706560000) * (688827421914352247064032706560000 : Int) = (-418258885718496106875037113841399 : Int) * 688827421914352247064032706560000 * 2152585693482350772075102208 := rfl
  have hBridge57 : ((q11EdgeS001G023082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G023082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS001G023082Y * q11EdgeS001G023082E2AtanValue.lo)) = N3.frac (-418258885718496106875037113841399) (688827421914352247064032706560000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((-965568386073 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-2065080013849 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G023082E2LogValue.hi) - (1 : Rat)) = N3.frac (-2065080013849) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (313242445333504405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (344413710957176123532016353280000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (125403594043898828369 : Int) * (-2065080013849 : Int) * (344413710957176123532016353280000 : Int) = (-258968455724888966402209394082281 : Int) * 313242445333504405000 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS001G023082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G023082E2LogValue.hi) - (1 : Rat))) = N3.frac (-258968455724888966402209394082281) (344413710957176123532016353280000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (62648489066700881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (2152585693482350772075102208 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (6976261152500000 : Int) * (1428817294817 : Int) * (2152585693482350772075102208 : Int) = (311493830870374271768515625 : Int) * 62648489066700881 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS001G023082Y * q11EdgeS001G023082E2AtanValue.hi) = N3.frac (311493830870374271768515625) (2152585693482350772075102208) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (344413710957176123532016353280000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (2152585693482350772075102208 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (344413710957176123532016353280000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-258968455724888966402209394082281 : Int) * 2152585693482350772075102208 + (311493830870374271768515625 : Int) * 344413710957176123532016353280000) * (344413710957176123532016353280000 : Int) = (-209129442785629082919246894082281 : Int) * 344413710957176123532016353280000 * 2152585693482350772075102208 := rfl
  have hBridge77 : ((q11EdgeS001G023082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G023082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS001G023082Y * q11EdgeS001G023082E2AtanValue.hi)) = N3.frac (-209129442785629082919246894082281) (344413710957176123532016353280000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (688827421914352247064032706560000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-667628049694 : Int) * 688827421914352247064032706560000 ≤ (-418258885718496106875037113841399 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 305452833795671755111365005541376 rfl
  have hInt80 : (-418258885718496106875037113841399 : Int) * 1099511627776 < ((-667628049694 : Int)+1) * 688827421914352247064032706560000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 383374588118680491952667701018623 rfl
  have hBridge81 : (rdn ((q11EdgeS001G023082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G023082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS001G023082Y * q11EdgeS001G023082E2AtanValue.lo))) = N3.frac (-667628049694) 1099511627776 := root129_rdn_cert (-667628049694 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (344413710957176123532016353280000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-667628049458 : Int)-1) * 344413710957176123532016353280000 < (-209129442785629082919246894082281 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 160418451699677205175612886482943 rfl
  have hInt84 : (-209129442785629082919246894082281 : Int) * 1099511627776 ≤ (-667628049458 : Int) * 344413710957176123532016353280000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 183995259257498918356403466797056 rfl
  have hBridge85 : (rup ((q11EdgeS001G023082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G023082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS001G023082Y * q11EdgeS001G023082E2AtanValue.hi))) = N3.frac (-667628049458) 1099511627776 := root129_rup_cert (-667628049458 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G023082E2.g.lo = N3.frac (-333814024847) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-667628049694 : Int) * 549755813888 = (-333814024847 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G023082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G023082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS001G023082Y * q11EdgeS001G023082E2AtanValue.lo))) = q11EdgeS001G023082E2.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G023082E2.g.hi = N3.frac (-333814024729) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-667628049458 : Int) * 549755813888 = (-333814024729 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G023082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G023082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS001G023082Y * q11EdgeS001G023082E2AtanValue.hi))) = q11EdgeS001G023082E2.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G023082E2.l.lo = N3.frac (-1931136773319) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (-1931136773319 : Int) * 2199023255552 = (-1931136773319 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G023082E2LogValue.lo) = q11EdgeS001G023082E2.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G023082E2.l.hi = N3.frac (-965568386073) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (-965568386073 : Int) * 1099511627776 = (-965568386073 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G023082E2LogValue.hi) = q11EdgeS001G023082E2.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G023082E2.a.lo = N3.frac (1428817294815) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1428817294815 : Int) * 1099511627776 = (1428817294815 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS001G023082E2AtanValue.lo = q11EdgeS001G023082E2.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G023082E2.a.hi = N3.frac (1428817294817) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1428817294817 : Int) * 1099511627776 = (1428817294817 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS001G023082E2AtanValue.hi = q11EdgeS001G023082E2.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G023082E2_exact : edge (q11EdgeS001G023082X - 2) q11EdgeS001G023082Y = q11EdgeS001G023082E2 := by
  rw [q11EdgeS001G023082E2U_exact]
  exact q11EdgeS001G023082E2AtU_exact

end Li2Lean.P0.Q11Data
end
