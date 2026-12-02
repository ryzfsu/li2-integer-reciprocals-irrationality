/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S001G026.Coordinates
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
def q11EdgeS001G026082E2U : Rat := ((2003982739309830288481 : Rat) / 5013030071942223845000)
def q11EdgeS001G026082E2LogArgument : Rat := ((4357601820812811549189123866578219681287361 : Rat) / 25130470502197057979084271764086584025000000)
def q11EdgeS001G026082E2AtanArgument : Rat := ((2003982739309830288481 : Rat) / 584512618650000000000)
theorem q11EdgeS001G026082E2U_exact : q11EdgeS001G026082X - 2 = q11EdgeS001G026082E2U := by
  have hBridge1 : q11EdgeS001G026082X = N3.frac (12030042883194277978481) (5013030071942223845000) := rfl
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt3 : (5013030071942223845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5013030071942223845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12030042883194277978481 : Int) * 1 - (2 : Int) * 5013030071942223845000) * (5013030071942223845000 : Int) = (2003982739309830288481 : Int) * 5013030071942223845000 * 1 := rfl
  have hBridge7 : (q11EdgeS001G026082X - (2 : Rat)) = N3.frac (2003982739309830288481) (5013030071942223845000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS001G026082E2U = N3.frac (2003982739309830288481) (5013030071942223845000) := rfl
  have hInt9 : (5013030071942223845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5013030071942223845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (2003982739309830288481 : Int) * 5013030071942223845000 = (2003982739309830288481 : Int) * 5013030071942223845000 := rfl
  have hBridge12 : (q11EdgeS001G026082X - (2 : Rat)) = q11EdgeS001G026082E2U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS001G026082E2LogArgument_exact : q11EdgeS001G026082E2U ^ 2 + q11EdgeS001G026082Y ^ 2 = q11EdgeS001G026082E2LogArgument := by
  have hBridge1 : q11EdgeS001G026082E2U = N3.frac (2003982739309830288481) (5013030071942223845000) := rfl
  have hInt2 : (5013030071942223845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5013030071942223845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25130470502197057979084271764086584025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2003982739309830288481 : Int) * (2003982739309830288481 : Int) * (25130470502197057979084271764086584025000000 : Int) = (4015946819451731221366623866578219681287361 : Int) * 5013030071942223845000 * 5013030071942223845000 := rfl
  have hBridge6 : (q11EdgeS001G026082E2U * q11EdgeS001G026082E2U) = N3.frac (4015946819451731221366623866578219681287361) (25130470502197057979084271764086584025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G026082E2U ^ 2) = (q11EdgeS001G026082E2U * q11EdgeS001G026082E2U) := pow_two q11EdgeS001G026082E2U
  have hBridge8 : (q11EdgeS001G026082E2U ^ 2) = N3.frac (4015946819451731221366623866578219681287361) (25130470502197057979084271764086584025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G026082Y = N3.frac (116902523730000000) (1002606014388444769) := rfl
  have hInt10 : (1002606014388444769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1002606014388444769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1005218820087882319163370870563463361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (116902523730000000 : Int) * (116902523730000000 : Int) * (1005218820087882319163370870563463361 : Int) = (13666200054443213112900000000000000 : Int) * 1002606014388444769 * 1002606014388444769 := rfl
  have hBridge14 : (q11EdgeS001G026082Y * q11EdgeS001G026082Y) = N3.frac (13666200054443213112900000000000000) (1005218820087882319163370870563463361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS001G026082Y ^ 2) = (q11EdgeS001G026082Y * q11EdgeS001G026082Y) := pow_two q11EdgeS001G026082Y
  have hBridge16 : (q11EdgeS001G026082Y ^ 2) = N3.frac (13666200054443213112900000000000000) (1005218820087882319163370870563463361) := hBridge15.trans hBridge14
  have hInt17 : (25130470502197057979084271764086584025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1005218820087882319163370870563463361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (25130470502197057979084271764086584025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((4015946819451731221366623866578219681287361 : Int) * 1005218820087882319163370870563463361 + (13666200054443213112900000000000000 : Int) * 25130470502197057979084271764086584025000000) * (25130470502197057979084271764086584025000000 : Int) = (4357601820812811549189123866578219681287361 : Int) * 25130470502197057979084271764086584025000000 * 1005218820087882319163370870563463361 := rfl
  have hBridge21 : ((q11EdgeS001G026082E2U ^ 2) + (q11EdgeS001G026082Y ^ 2)) = N3.frac (4357601820812811549189123866578219681287361) (25130470502197057979084271764086584025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G026082E2LogArgument = N3.frac (4357601820812811549189123866578219681287361) (25130470502197057979084271764086584025000000) := rfl
  have hInt23 : (25130470502197057979084271764086584025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25130470502197057979084271764086584025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4357601820812811549189123866578219681287361 : Int) * 25130470502197057979084271764086584025000000 = (4357601820812811549189123866578219681287361 : Int) * 25130470502197057979084271764086584025000000 := rfl
  have hBridge26 : ((q11EdgeS001G026082E2U ^ 2) + (q11EdgeS001G026082Y ^ 2)) = q11EdgeS001G026082E2LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G026082E2AtanArgument_exact : q11EdgeS001G026082E2U / q11EdgeS001G026082Y = q11EdgeS001G026082E2AtanArgument := by
  have hBridge1 : q11EdgeS001G026082E2U = N3.frac (2003982739309830288481) (5013030071942223845000) := rfl
  have hBridge2 : q11EdgeS001G026082Y = N3.frac (116902523730000000) (1002606014388444769) := rfl
  have hInt3 : (5013030071942223845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1002606014388444769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (584512618650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (116902523730000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (2003982739309830288481 : Int) * 1002606014388444769 * (584512618650000000000 : Int) = (2003982739309830288481 : Int) * 5013030071942223845000 * (116902523730000000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G026082E2U / q11EdgeS001G026082Y) = N3.frac (2003982739309830288481) (584512618650000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G026082E2AtanArgument = N3.frac (2003982739309830288481) (584512618650000000000) := rfl
  have hInt10 : (584512618650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (584512618650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (2003982739309830288481 : Int) * 584512618650000000000 = (2003982739309830288481 : Int) * 584512618650000000000 := rfl
  have hBridge13 : (q11EdgeS001G026082E2U / q11EdgeS001G026082Y) = q11EdgeS001G026082E2AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G026082E2LogK : Int := -2
def q11EdgeS001G026082E2LogDown : Rat := ((762617456093 : Rat) / 1099511627776)
def q11EdgeS001G026082E2LogUp : Rat := ((381308728047 : Rat) / 549755813888)
def q11EdgeS001G026082E2LogY : Rat := ((-336894171683 : Rat) / 1862129083869)
theorem q11EdgeS001G026082E2LogK_exact : logRed q11EdgeS001G026082E2LogArgument = q11EdgeS001G026082E2LogK := by
  have hBridge1 : q11EdgeS001G026082E2LogArgument = N3.frac (4357601820812811549189123866578219681287361) (25130470502197057979084271764086584025000000) := rfl
  have hInt2 : (25130470502197057979084271764086584025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (4938610133805944644757516968343407854786241 : Int) * 4357601820812811549189123866578219681287361 + (-856350720113892618206003577395654909946894 : Int) * 25130470502197057979084271764086584025000000 = 1 := rfl
  have hBridge4 : q11EdgeS001G026082E2LogArgument.num = (4357601820812811549189123866578219681287361 : Int) ∧ q11EdgeS001G026082E2LogArgument.den = (25130470502197057979084271764086584025000000 : Nat) := N3.canonical hInt2 (4938610133805944644757516968343407854786241) (-856350720113892618206003577395654909946894) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 141 ≤ 4357601820812811549189123866578219681287361 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (4357601820812811549189123866578219681287361 : Nat) < 2 ^ (141 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 4357601820812811549189123866578219681287361 = 141 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 25130470502197057979084271764086584025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (25130470502197057979084271764086584025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 25130470502197057979084271764086584025000000 = 144 := N3.log2 hInt8 hInt9
  have hInt11 : (-3 : Int) < 0 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt12 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge13 : ((2 : Rat) ^ 3) = 8 := by exact_mod_cast hInt12
  have hBridge14 : ((1 : Rat) / 8) = N3.frac (1) (8) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge15 : pow2z (-3 : Int) = ((1 : Rat) / 8) := by rw [root129_pow2z_neg _ hInt11]; change 1 / (2 : Rat) ^ 3 = ((1 : Rat) / 8); rw [hBridge13]
  have hBridge16 : pow2z (-3 : Int) = ((1 : Rat) / 8) := hBridge15
  have hBridge17 : pow2z (-3 : Int) = N3.frac (1) (8) := hBridge16.trans hBridge14
  have hInt18 : (25130470502197057979084271764086584025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3141308812774632247385533970510823003125000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (4357601820812811549189123866578219681287361 : Int) * 8 * (3141308812774632247385533970510823003125000 : Int) = (4357601820812811549189123866578219681287361 : Int) * 25130470502197057979084271764086584025000000 * (1 : Int) := rfl
  have hBridge23 : (q11EdgeS001G026082E2LogArgument / pow2z (-3 : Int)) = N3.frac (4357601820812811549189123866578219681287361) (3141308812774632247385533970510823003125000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge17).trans (N3.div hInt18 hInt21 hInt19 hInt20 hInt22)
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
  have hInt41 : 0 < (3141308812774632247385533970510823003125000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3141308812774632247385533970510823003124999 rfl
  have hInt42 : (4 : Int) * 3141308812774632247385533970510823003125000 < (4357601820812811549189123866578219681287361 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 507570211339905658025235717691367031362082 rfl
  have hBridge43 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS001G026082E2LogArgument / pow2z (-3 : Int)) := by simpa only [hBridge31, hBridge23] using N3.lt hInt40 hInt41 hInt42
  have hInt44 : (141 : Int) - 144 = -3 := rfl
  have he : (Nat.log2 q11EdgeS001G026082E2LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G026082E2LogArgument.den : Int) = -3 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 4357601820812811549189123866578219681287361 : Int) - (Nat.log2 25130470502197057979084271764086584025000000 : Int)) = -3
    rw [hBridge7, hBridge10]
    exact hInt44
  exact root129_logRed_upper q11EdgeS001G026082E2LogArgument (-3) he hBridge43
theorem q11EdgeS001G026082E2LogDown_exact : rdn (q11EdgeS001G026082E2LogArgument / pow2z q11EdgeS001G026082E2LogK) = q11EdgeS001G026082E2LogDown := by
  have hInt1 : (-2 : Int) < 0 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1 rfl
  have hInt2 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge3 : ((2 : Rat) ^ 2) = 4 := by exact_mod_cast hInt2
  have hBridge4 : ((1 : Rat) / 4) = N3.frac (1) (4) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : pow2z (-2 : Int) = ((1 : Rat) / 4) := by rw [root129_pow2z_neg _ hInt1]; change 1 / (2 : Rat) ^ 2 = ((1 : Rat) / 4); rw [hBridge3]
  have hBridge6 : pow2z (-2 : Int) = ((1 : Rat) / 4) := hBridge5
  have hBridge7 : pow2z (-2 : Int) = N3.frac (1) (4) := hBridge6.trans hBridge4
  have hBridge8 : pow2z q11EdgeS001G026082E2LogK = pow2z (-2 : Int) := by simp only [q11EdgeS001G026082E2LogK]
  have hBridge9 : pow2z q11EdgeS001G026082E2LogK = N3.frac (1) (4) := hBridge8.trans hBridge7
  have hBridge10 : q11EdgeS001G026082E2LogArgument = N3.frac (4357601820812811549189123866578219681287361) (25130470502197057979084271764086584025000000) := rfl
  have hInt11 : (25130470502197057979084271764086584025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (6282617625549264494771067941021646006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (4357601820812811549189123866578219681287361 : Int) * 4 * (6282617625549264494771067941021646006250000 : Int) = (4357601820812811549189123866578219681287361 : Int) * 25130470502197057979084271764086584025000000 * (1 : Int) := rfl
  have hBridge16 : (q11EdgeS001G026082E2LogArgument / pow2z q11EdgeS001G026082E2LogK) = N3.frac (4357601820812811549189123866578219681287361) (6282617625549264494771067941021646006250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge9).trans (N3.div hInt11 hInt14 hInt12 hInt13 hInt15)
  have hInt17 : 0 < (6282617625549264494771067941021646006250000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt18 : (762617456093 : Int) * 6282617625549264494771067941021646006250000 ≤ (4357601820812811549189123866578219681287361 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 131770994547141817914328266438041744089136 rfl
  have hInt19 : (4357601820812811549189123866578219681287361 : Int) * 1099511627776 < ((762617456093 : Int)+1) * 6282617625549264494771067941021646006250000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6150846631002122676856739674583604262160863 rfl
  have hBridge20 : (rdn (q11EdgeS001G026082E2LogArgument / pow2z q11EdgeS001G026082E2LogK)) = N3.frac (762617456093) 1099511627776 := root129_rdn_cert (762617456093 : Int) hInt17 hBridge16 hInt18 hInt19
  have hBridge21 : q11EdgeS001G026082E2LogDown = N3.frac (762617456093) (1099511627776) := rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (762617456093 : Int) * 1099511627776 = (762617456093 : Int) * 1099511627776 := rfl
  have hBridge25 : (rdn (q11EdgeS001G026082E2LogArgument / pow2z q11EdgeS001G026082E2LogK)) = q11EdgeS001G026082E2LogDown := by simpa only [hBridge20, hBridge21] using N3.eq hInt22 hInt23 hInt24
  exact hBridge25
theorem q11EdgeS001G026082E2LogUp_exact : rup (q11EdgeS001G026082E2LogArgument / pow2z q11EdgeS001G026082E2LogK) = q11EdgeS001G026082E2LogUp := by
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
  have hBridge15 : pow2z q11EdgeS001G026082E2LogK = pow2z (-2 : Int) := by simp only [q11EdgeS001G026082E2LogK]
  have hBridge16 : pow2z q11EdgeS001G026082E2LogK = N3.frac (1) (4) := hBridge15.trans hBridge14
  have hBridge17 : q11EdgeS001G026082E2LogArgument = N3.frac (4357601820812811549189123866578219681287361) (25130470502197057979084271764086584025000000) := rfl
  have hInt18 : (25130470502197057979084271764086584025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (6282617625549264494771067941021646006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (4357601820812811549189123866578219681287361 : Int) * 4 * (6282617625549264494771067941021646006250000 : Int) = (4357601820812811549189123866578219681287361 : Int) * 25130470502197057979084271764086584025000000 * (1 : Int) := rfl
  have hBridge23 : (q11EdgeS001G026082E2LogArgument / pow2z q11EdgeS001G026082E2LogK) = N3.frac (4357601820812811549189123866578219681287361) (6282617625549264494771067941021646006250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge17 hBridge16).trans (N3.div hInt18 hInt21 hInt19 hInt20 hInt22)
  have hInt24 : 0 < (6282617625549264494771067941021646006250000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt25 : ((762617456094 : Int)-1) * 6282617625549264494771067941021646006250000 < (4357601820812811549189123866578219681287361 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 131770994547141817914328266438041744089135 rfl
  have hInt26 : (4357601820812811549189123866578219681287361 : Int) * 1099511627776 ≤ (762617456094 : Int) * 6282617625549264494771067941021646006250000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6150846631002122676856739674583604262160864 rfl
  have hBridge27 : (rup (q11EdgeS001G026082E2LogArgument / pow2z q11EdgeS001G026082E2LogK)) = N3.frac (762617456094) 1099511627776 := root129_rup_cert (762617456094 : Int) hInt24 hBridge23 hInt25 hInt26
  have hBridge28 : q11EdgeS001G026082E2LogUp = N3.frac (381308728047) (549755813888) := rfl
  have hInt29 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (762617456094 : Int) * 549755813888 = (381308728047 : Int) * 1099511627776 := rfl
  have hBridge32 : (rup (q11EdgeS001G026082E2LogArgument / pow2z q11EdgeS001G026082E2LogK)) = q11EdgeS001G026082E2LogUp := by simpa only [hBridge27, hBridge28] using N3.eq hInt29 hInt30 hInt31
  exact hBridge32
theorem q11EdgeS001G026082E2LogY_exact : logCoordinate q11EdgeS001G026082E2LogDown = q11EdgeS001G026082E2LogY := by
  have hBridge1 : q11EdgeS001G026082E2LogDown = N3.frac (762617456093) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((762617456093 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-336894171683 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS001G026082E2LogDown - (1 : Rat)) = N3.frac (-336894171683) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((762617456093 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1862129083869 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS001G026082E2LogDown + (1 : Rat)) = N3.frac (1862129083869) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1862129083869 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1862129083869 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-336894171683 : Int) * 1099511627776 * (1862129083869 : Int) = (-336894171683 : Int) * 1099511627776 * (1862129083869 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G026082E2LogDown - (1 : Rat)) / (q11EdgeS001G026082E2LogDown + (1 : Rat))) = N3.frac (-336894171683) (1862129083869) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G026082E2LogDown = ((q11EdgeS001G026082E2LogDown - (1 : Rat)) / (q11EdgeS001G026082E2LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G026082E2LogDown = N3.frac (-336894171683) (1862129083869) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G026082E2LogY = N3.frac (-336894171683) (1862129083869) := rfl
  have hInt23 : (1862129083869 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1862129083869 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-336894171683 : Int) * 1862129083869 = (-336894171683 : Int) * 1862129083869 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G026082E2LogDown = q11EdgeS001G026082E2LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G026082E2LogH0 : Rat := ((195148643403590356011753040022764978084157874564032908258902868656674699631455950132501665919769687820550521212800720723482092 : Rat) / 193000556763732723197888110869381329796356930759646523785246008952661335401361610470905598330442899768706397634393225787793385)
def q11EdgeS001G026082E2LogH1 : Rat := ((18926259855769658243098295250987472403273027744782302710692917110246332252862926342923971966508397163 : Rat) / 55659460875003485791246839664070875747494185705268040474663997955626475591767699365648945905305482785)
def q11EdgeS001G026082E2LogH2 : Rat := ((3287346676947505312798543513764208988438266965095726737436310648058240937312 : Rat) / 16051640662822134900673244652029472922745316359199579426362228541139590508185)
def q11EdgeS001G026082E2LogH3 : Rat := ((135718267378999041262343846424529870817419743338215 : Rat) / 925827034318534944122044734005821505030947846141917)
def q11EdgeS001G026082E2LogH4 : Rat := ((4351583457902731745285908 : Rat) / 38142771974898813596100771)
def q11EdgeS001G026082E2LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G026082E2LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G026082E2LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G026082E2LogP1 : Rat := ((113497682913974679052489 : Rat) / 3467524724990801236009161)
def q11EdgeS001G026082E2LogP2 : Rat := ((12881724026841139793652629610096274854817095121 : Rat) / 12023727718422531741844736805270409156246075923921)
def q11EdgeS001G026082E2LogP3 : Rat := ((1462045828983744731892398713293143964879297675338579009782935664806169 : Rat) / 41692573150187363378372064031245384214922899634284621886655139067895040281)
def q11EdgeS001G026082E2LogP4 : Rat := ((165938813903696310054947038445378380260504100202304482919791943573972318363624419104762004641 : Rat) / 144570028246762300756485297828755521422062820013683222012114280404224611926669349001685573780014241)
def q11EdgeS001G026082E2LogP5 : Rat := ((18833670883562776603171315795261137216071250757550927031683652070317238045221826444520669434851344859544338100601449 : Rat) / 501300147438266813501008080180211246224303716258822139701937685591328143899640546677676878780371168230406227621800586461801)
def q11EdgeS001G026082E2LogP6 : Rat := ((2137578006048765347128273864891665975813306910833911098642714308224086862256814761326485398124016259970712699328796009438519819272340456561 : Rat) / 1738270655883724245216851920113919127192647926335217923070346033760760499069710137312772506784310543888025046750122658335930762131044612758612558961)
theorem q11EdgeS001G026082E2LogH6_exact : hsum (q11EdgeS001G026082E2LogY ^ 2) 6 0 = q11EdgeS001G026082E2LogH6 := by
  have hBridge1 : q11EdgeS001G026082E2LogY = N3.frac (-336894171683) (1862129083869) := rfl
  have hInt2 : (1862129083869 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1862129083869 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3467524724990801236009161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-336894171683 : Int) * (-336894171683 : Int) * (3467524724990801236009161 : Int) = (113497682913974679052489 : Int) * 1862129083869 * 1862129083869 := rfl
  have hBridge6 : (q11EdgeS001G026082E2LogY * q11EdgeS001G026082E2LogY) = N3.frac (113497682913974679052489) (3467524724990801236009161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G026082E2LogY ^ 2) = (q11EdgeS001G026082E2LogY * q11EdgeS001G026082E2LogY) := pow_two q11EdgeS001G026082E2LogY
  have hBridge8 : (q11EdgeS001G026082E2LogY ^ 2) = N3.frac (113497682913974679052489) (3467524724990801236009161) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G026082E2LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G026082E2LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G026082E2LogH5_exact : hsum (q11EdgeS001G026082E2LogY ^ 2) 5 1 = q11EdgeS001G026082E2LogH5 := by
  have hBridge1 : q11EdgeS001G026082E2LogY = N3.frac (-336894171683) (1862129083869) := rfl
  have hInt2 : (1862129083869 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1862129083869 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3467524724990801236009161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-336894171683 : Int) * (-336894171683 : Int) * (3467524724990801236009161 : Int) = (113497682913974679052489 : Int) * 1862129083869 * 1862129083869 := rfl
  have hBridge6 : (q11EdgeS001G026082E2LogY * q11EdgeS001G026082E2LogY) = N3.frac (113497682913974679052489) (3467524724990801236009161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G026082E2LogY ^ 2) = (q11EdgeS001G026082E2LogY * q11EdgeS001G026082E2LogY) := pow_two q11EdgeS001G026082E2LogY
  have hBridge8 : (q11EdgeS001G026082E2LogY ^ 2) = N3.frac (113497682913974679052489) (3467524724990801236009161) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G026082E2LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G026082E2LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3467524724990801236009161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (113497682913974679052489 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3467524724990801236009161 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G026082E2LogY ^ 2) * q11EdgeS001G026082E2LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G026082E2LogY ^ 2) * q11EdgeS001G026082E2LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G026082E2LogY ^ 2) * q11EdgeS001G026082E2LogH6)) = q11EdgeS001G026082E2LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G026082E2LogY ^ 2) 5 0 q11EdgeS001G026082E2LogH6 q11EdgeS001G026082E2LogH5 q11EdgeS001G026082E2LogH6_exact hBridge32
theorem q11EdgeS001G026082E2LogH4_exact : hsum (q11EdgeS001G026082E2LogY ^ 2) 4 2 = q11EdgeS001G026082E2LogH4 := by
  have hBridge1 : q11EdgeS001G026082E2LogY = N3.frac (-336894171683) (1862129083869) := rfl
  have hInt2 : (1862129083869 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1862129083869 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3467524724990801236009161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-336894171683 : Int) * (-336894171683 : Int) * (3467524724990801236009161 : Int) = (113497682913974679052489 : Int) * 1862129083869 * 1862129083869 := rfl
  have hBridge6 : (q11EdgeS001G026082E2LogY * q11EdgeS001G026082E2LogY) = N3.frac (113497682913974679052489) (3467524724990801236009161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G026082E2LogY ^ 2) = (q11EdgeS001G026082E2LogY * q11EdgeS001G026082E2LogY) := pow_two q11EdgeS001G026082E2LogY
  have hBridge8 : (q11EdgeS001G026082E2LogY ^ 2) = N3.frac (113497682913974679052489) (3467524724990801236009161) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G026082E2LogH4 = N3.frac (4351583457902731745285908) (38142771974898813596100771) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G026082E2LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3467524724990801236009161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (38142771974898813596100771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (113497682913974679052489 : Int) * (1 : Int) * (38142771974898813596100771 : Int) = (113497682913974679052489 : Int) * 3467524724990801236009161 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G026082E2LogY ^ 2) * q11EdgeS001G026082E2LogH5) = N3.frac (113497682913974679052489) (38142771974898813596100771) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (38142771974898813596100771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (38142771974898813596100771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 38142771974898813596100771 + (113497682913974679052489 : Int) * 9) * (38142771974898813596100771 : Int) = (4351583457902731745285908 : Int) * 9 * 38142771974898813596100771 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G026082E2LogY ^ 2) * q11EdgeS001G026082E2LogH5)) = N3.frac (4351583457902731745285908) (38142771974898813596100771) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (38142771974898813596100771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (38142771974898813596100771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (4351583457902731745285908 : Int) * 38142771974898813596100771 = (4351583457902731745285908 : Int) * 38142771974898813596100771 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G026082E2LogY ^ 2) * q11EdgeS001G026082E2LogH5)) = q11EdgeS001G026082E2LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G026082E2LogY ^ 2) 4 1 q11EdgeS001G026082E2LogH5 q11EdgeS001G026082E2LogH4 q11EdgeS001G026082E2LogH5_exact hBridge32
theorem q11EdgeS001G026082E2LogH3_exact : hsum (q11EdgeS001G026082E2LogY ^ 2) 3 3 = q11EdgeS001G026082E2LogH3 := by
  have hBridge1 : q11EdgeS001G026082E2LogY = N3.frac (-336894171683) (1862129083869) := rfl
  have hInt2 : (1862129083869 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1862129083869 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3467524724990801236009161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-336894171683 : Int) * (-336894171683 : Int) * (3467524724990801236009161 : Int) = (113497682913974679052489 : Int) * 1862129083869 * 1862129083869 := rfl
  have hBridge6 : (q11EdgeS001G026082E2LogY * q11EdgeS001G026082E2LogY) = N3.frac (113497682913974679052489) (3467524724990801236009161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G026082E2LogY ^ 2) = (q11EdgeS001G026082E2LogY * q11EdgeS001G026082E2LogY) := pow_two q11EdgeS001G026082E2LogY
  have hBridge8 : (q11EdgeS001G026082E2LogY ^ 2) = N3.frac (113497682913974679052489) (3467524724990801236009161) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G026082E2LogH3 = N3.frac (135718267378999041262343846424529870817419743338215) (925827034318534944122044734005821505030947846141917) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G026082E2LogH4 = N3.frac (4351583457902731745285908) (38142771974898813596100771) := rfl
  have hInt19 : (3467524724990801236009161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (38142771974898813596100771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (132261004902647849160292104857974500718706835163131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (113497682913974679052489 : Int) * (4351583457902731745285908 : Int) * (132261004902647849160292104857974500718706835163131 : Int) = (493894639478741728864534509507910014101844025012 : Int) * 3467524724990801236009161 * 38142771974898813596100771 := rfl
  have hBridge23 : ((q11EdgeS001G026082E2LogY ^ 2) * q11EdgeS001G026082E2LogH4) = N3.frac (493894639478741728864534509507910014101844025012) (132261004902647849160292104857974500718706835163131) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (132261004902647849160292104857974500718706835163131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (925827034318534944122044734005821505030947846141917 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 132261004902647849160292104857974500718706835163131 + (493894639478741728864534509507910014101844025012 : Int) * 7) * (925827034318534944122044734005821505030947846141917 : Int) = (135718267378999041262343846424529870817419743338215 : Int) * 7 * 132261004902647849160292104857974500718706835163131 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G026082E2LogY ^ 2) * q11EdgeS001G026082E2LogH4)) = N3.frac (135718267378999041262343846424529870817419743338215) (925827034318534944122044734005821505030947846141917) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (925827034318534944122044734005821505030947846141917 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (925827034318534944122044734005821505030947846141917 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (135718267378999041262343846424529870817419743338215 : Int) * 925827034318534944122044734005821505030947846141917 = (135718267378999041262343846424529870817419743338215 : Int) * 925827034318534944122044734005821505030947846141917 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G026082E2LogY ^ 2) * q11EdgeS001G026082E2LogH4)) = q11EdgeS001G026082E2LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G026082E2LogY ^ 2) 3 2 q11EdgeS001G026082E2LogH4 q11EdgeS001G026082E2LogH3 q11EdgeS001G026082E2LogH4_exact hBridge32
theorem q11EdgeS001G026082E2LogH2_exact : hsum (q11EdgeS001G026082E2LogY ^ 2) 2 4 = q11EdgeS001G026082E2LogH2 := by
  have hBridge1 : q11EdgeS001G026082E2LogY = N3.frac (-336894171683) (1862129083869) := rfl
  have hInt2 : (1862129083869 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1862129083869 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3467524724990801236009161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-336894171683 : Int) * (-336894171683 : Int) * (3467524724990801236009161 : Int) = (113497682913974679052489 : Int) * 1862129083869 * 1862129083869 := rfl
  have hBridge6 : (q11EdgeS001G026082E2LogY * q11EdgeS001G026082E2LogY) = N3.frac (113497682913974679052489) (3467524724990801236009161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G026082E2LogY ^ 2) = (q11EdgeS001G026082E2LogY * q11EdgeS001G026082E2LogY) := pow_two q11EdgeS001G026082E2LogY
  have hBridge8 : (q11EdgeS001G026082E2LogY ^ 2) = N3.frac (113497682913974679052489) (3467524724990801236009161) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G026082E2LogH2 = N3.frac (3287346676947505312798543513764208988438266965095726737436310648058240937312) (16051640662822134900673244652029472922745316359199579426362228541139590508185) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G026082E2LogH3 = N3.frac (135718267378999041262343846424529870817419743338215) (925827034318534944122044734005821505030947846141917) := rfl
  have hInt19 : (3467524724990801236009161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (925827034318534944122044734005821505030947846141917 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3210328132564426980134648930405894584549063271839915885272445708227918101637 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (113497682913974679052489 : Int) * (135718267378999041262343846424529870817419743338215 : Int) * (3210328132564426980134648930405894584549063271839915885272445708227918101637 : Int) = (15403708876615666532778916671662880777840738651162170432772987966064567135 : Int) * 3467524724990801236009161 * 925827034318534944122044734005821505030947846141917 := rfl
  have hBridge23 : ((q11EdgeS001G026082E2LogY ^ 2) * q11EdgeS001G026082E2LogH3) = N3.frac (15403708876615666532778916671662880777840738651162170432772987966064567135) (3210328132564426980134648930405894584549063271839915885272445708227918101637) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3210328132564426980134648930405894584549063271839915885272445708227918101637 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (16051640662822134900673244652029472922745316359199579426362228541139590508185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3210328132564426980134648930405894584549063271839915885272445708227918101637 + (15403708876615666532778916671662880777840738651162170432772987966064567135 : Int) * 5) * (16051640662822134900673244652029472922745316359199579426362228541139590508185 : Int) = (3287346676947505312798543513764208988438266965095726737436310648058240937312 : Int) * 5 * 3210328132564426980134648930405894584549063271839915885272445708227918101637 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G026082E2LogY ^ 2) * q11EdgeS001G026082E2LogH3)) = N3.frac (3287346676947505312798543513764208988438266965095726737436310648058240937312) (16051640662822134900673244652029472922745316359199579426362228541139590508185) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (16051640662822134900673244652029472922745316359199579426362228541139590508185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (16051640662822134900673244652029472922745316359199579426362228541139590508185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3287346676947505312798543513764208988438266965095726737436310648058240937312 : Int) * 16051640662822134900673244652029472922745316359199579426362228541139590508185 = (3287346676947505312798543513764208988438266965095726737436310648058240937312 : Int) * 16051640662822134900673244652029472922745316359199579426362228541139590508185 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G026082E2LogY ^ 2) * q11EdgeS001G026082E2LogH3)) = q11EdgeS001G026082E2LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G026082E2LogY ^ 2) 2 3 q11EdgeS001G026082E2LogH3 q11EdgeS001G026082E2LogH2 q11EdgeS001G026082E2LogH3_exact hBridge32
theorem q11EdgeS001G026082E2LogH1_exact : hsum (q11EdgeS001G026082E2LogY ^ 2) 1 5 = q11EdgeS001G026082E2LogH1 := by
  have hBridge1 : q11EdgeS001G026082E2LogY = N3.frac (-336894171683) (1862129083869) := rfl
  have hInt2 : (1862129083869 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1862129083869 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3467524724990801236009161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-336894171683 : Int) * (-336894171683 : Int) * (3467524724990801236009161 : Int) = (113497682913974679052489 : Int) * 1862129083869 * 1862129083869 := rfl
  have hBridge6 : (q11EdgeS001G026082E2LogY * q11EdgeS001G026082E2LogY) = N3.frac (113497682913974679052489) (3467524724990801236009161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G026082E2LogY ^ 2) = (q11EdgeS001G026082E2LogY * q11EdgeS001G026082E2LogY) := pow_two q11EdgeS001G026082E2LogY
  have hBridge8 : (q11EdgeS001G026082E2LogY ^ 2) = N3.frac (113497682913974679052489) (3467524724990801236009161) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G026082E2LogH1 = N3.frac (18926259855769658243098295250987472403273027744782302710692917110246332252862926342923971966508397163) (55659460875003485791246839664070875747494185705268040474663997955626475591767699365648945905305482785) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G026082E2LogH2 = N3.frac (3287346676947505312798543513764208988438266965095726737436310648058240937312) (16051640662822134900673244652029472922745316359199579426362228541139590508185) := rfl
  have hInt19 : (3467524724990801236009161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (16051640662822134900673244652029472922745316359199579426362228541139590508185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (55659460875003485791246839664070875747494185705268040474663997955626475591767699365648945905305482785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (113497682913974679052489 : Int) * (3287346676947505312798543513764208988438266965095726737436310648058240937312 : Int) * (55659460875003485791246839664070875747494185705268040474663997955626475591767699365648945905305482785 : Int) = (373106230768496312682682029630513820774965843026289219138251125037507055607026554374323331406569568 : Int) * 3467524724990801236009161 * 16051640662822134900673244652029472922745316359199579426362228541139590508185 := rfl
  have hBridge23 : ((q11EdgeS001G026082E2LogY ^ 2) * q11EdgeS001G026082E2LogH2) = N3.frac (373106230768496312682682029630513820774965843026289219138251125037507055607026554374323331406569568) (55659460875003485791246839664070875747494185705268040474663997955626475591767699365648945905305482785) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (55659460875003485791246839664070875747494185705268040474663997955626475591767699365648945905305482785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (55659460875003485791246839664070875747494185705268040474663997955626475591767699365648945905305482785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 55659460875003485791246839664070875747494185705268040474663997955626475591767699365648945905305482785 + (373106230768496312682682029630513820774965843026289219138251125037507055607026554374323331406569568 : Int) * 3) * (55659460875003485791246839664070875747494185705268040474663997955626475591767699365648945905305482785 : Int) = (18926259855769658243098295250987472403273027744782302710692917110246332252862926342923971966508397163 : Int) * 3 * 55659460875003485791246839664070875747494185705268040474663997955626475591767699365648945905305482785 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G026082E2LogY ^ 2) * q11EdgeS001G026082E2LogH2)) = N3.frac (18926259855769658243098295250987472403273027744782302710692917110246332252862926342923971966508397163) (55659460875003485791246839664070875747494185705268040474663997955626475591767699365648945905305482785) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (55659460875003485791246839664070875747494185705268040474663997955626475591767699365648945905305482785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (55659460875003485791246839664070875747494185705268040474663997955626475591767699365648945905305482785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (18926259855769658243098295250987472403273027744782302710692917110246332252862926342923971966508397163 : Int) * 55659460875003485791246839664070875747494185705268040474663997955626475591767699365648945905305482785 = (18926259855769658243098295250987472403273027744782302710692917110246332252862926342923971966508397163 : Int) * 55659460875003485791246839664070875747494185705268040474663997955626475591767699365648945905305482785 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G026082E2LogY ^ 2) * q11EdgeS001G026082E2LogH2)) = q11EdgeS001G026082E2LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G026082E2LogY ^ 2) 1 4 q11EdgeS001G026082E2LogH2 q11EdgeS001G026082E2LogH1 q11EdgeS001G026082E2LogH2_exact hBridge32
theorem q11EdgeS001G026082E2LogH0_exact : hsum (q11EdgeS001G026082E2LogY ^ 2) 0 6 = q11EdgeS001G026082E2LogH0 := by
  have hBridge1 : q11EdgeS001G026082E2LogY = N3.frac (-336894171683) (1862129083869) := rfl
  have hInt2 : (1862129083869 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1862129083869 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3467524724990801236009161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-336894171683 : Int) * (-336894171683 : Int) * (3467524724990801236009161 : Int) = (113497682913974679052489 : Int) * 1862129083869 * 1862129083869 := rfl
  have hBridge6 : (q11EdgeS001G026082E2LogY * q11EdgeS001G026082E2LogY) = N3.frac (113497682913974679052489) (3467524724990801236009161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G026082E2LogY ^ 2) = (q11EdgeS001G026082E2LogY * q11EdgeS001G026082E2LogY) := pow_two q11EdgeS001G026082E2LogY
  have hBridge8 : (q11EdgeS001G026082E2LogY ^ 2) = N3.frac (113497682913974679052489) (3467524724990801236009161) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G026082E2LogH0 = N3.frac (195148643403590356011753040022764978084157874564032908258902868656674699631455950132501665919769687820550521212800720723482092) (193000556763732723197888110869381329796356930759646523785246008952661335401361610470905598330442899768706397634393225787793385) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G026082E2LogH1 = N3.frac (18926259855769658243098295250987472403273027744782302710692917110246332252862926342923971966508397163) (55659460875003485791246839664070875747494185705268040474663997955626475591767699365648945905305482785) := rfl
  have hInt19 : (3467524724990801236009161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (55659460875003485791246839664070875747494185705268040474663997955626475591767699365648945905305482785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (193000556763732723197888110869381329796356930759646523785246008952661335401361610470905598330442899768706397634393225787793385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (113497682913974679052489 : Int) * (18926259855769658243098295250987472403273027744782302710692917110246332252862926342923971966508397163 : Int) * (193000556763732723197888110869381329796356930759646523785246008952661335401361610470905598330442899768706397634393225787793385 : Int) = (2148086639857632813864929153383648287800943804386384473656859704013364230094339661596067589326788051844123578407494935688707 : Int) * 3467524724990801236009161 * 55659460875003485791246839664070875747494185705268040474663997955626475591767699365648945905305482785 := rfl
  have hBridge23 : ((q11EdgeS001G026082E2LogY ^ 2) * q11EdgeS001G026082E2LogH1) = N3.frac (2148086639857632813864929153383648287800943804386384473656859704013364230094339661596067589326788051844123578407494935688707) (193000556763732723197888110869381329796356930759646523785246008952661335401361610470905598330442899768706397634393225787793385) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (193000556763732723197888110869381329796356930759646523785246008952661335401361610470905598330442899768706397634393225787793385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (193000556763732723197888110869381329796356930759646523785246008952661335401361610470905598330442899768706397634393225787793385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 193000556763732723197888110869381329796356930759646523785246008952661335401361610470905598330442899768706397634393225787793385 + (2148086639857632813864929153383648287800943804386384473656859704013364230094339661596067589326788051844123578407494935688707 : Int) * 1) * (193000556763732723197888110869381329796356930759646523785246008952661335401361610470905598330442899768706397634393225787793385 : Int) = (195148643403590356011753040022764978084157874564032908258902868656674699631455950132501665919769687820550521212800720723482092 : Int) * 1 * 193000556763732723197888110869381329796356930759646523785246008952661335401361610470905598330442899768706397634393225787793385 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G026082E2LogY ^ 2) * q11EdgeS001G026082E2LogH1)) = N3.frac (195148643403590356011753040022764978084157874564032908258902868656674699631455950132501665919769687820550521212800720723482092) (193000556763732723197888110869381329796356930759646523785246008952661335401361610470905598330442899768706397634393225787793385) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (193000556763732723197888110869381329796356930759646523785246008952661335401361610470905598330442899768706397634393225787793385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (193000556763732723197888110869381329796356930759646523785246008952661335401361610470905598330442899768706397634393225787793385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (195148643403590356011753040022764978084157874564032908258902868656674699631455950132501665919769687820550521212800720723482092 : Int) * 193000556763732723197888110869381329796356930759646523785246008952661335401361610470905598330442899768706397634393225787793385 = (195148643403590356011753040022764978084157874564032908258902868656674699631455950132501665919769687820550521212800720723482092 : Int) * 193000556763732723197888110869381329796356930759646523785246008952661335401361610470905598330442899768706397634393225787793385 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G026082E2LogY ^ 2) * q11EdgeS001G026082E2LogH1)) = q11EdgeS001G026082E2LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G026082E2LogY ^ 2) 0 5 q11EdgeS001G026082E2LogH1 q11EdgeS001G026082E2LogH0 q11EdgeS001G026082E2LogH1_exact hBridge32
theorem q11EdgeS001G026082E2LogP0_exact : (q11EdgeS001G026082E2LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G026082E2LogP0 := by
  have hBridge1 : q11EdgeS001G026082E2LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G026082E2LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G026082E2LogP1_exact : (q11EdgeS001G026082E2LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G026082E2LogP1 := by
  have hBridge1 : q11EdgeS001G026082E2LogP1 = N3.frac (113497682913974679052489) (3467524724990801236009161) := rfl
  have hBridge2 : q11EdgeS001G026082E2LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G026082E2LogY = N3.frac (-336894171683) (1862129083869) := rfl
  have hInt4 : (1862129083869 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1862129083869 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3467524724990801236009161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-336894171683 : Int) * (-336894171683 : Int) * (3467524724990801236009161 : Int) = (113497682913974679052489 : Int) * 1862129083869 * 1862129083869 := rfl
  have hBridge8 : (q11EdgeS001G026082E2LogY * q11EdgeS001G026082E2LogY) = N3.frac (113497682913974679052489) (3467524724990801236009161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G026082E2LogY ^ 2) = (q11EdgeS001G026082E2LogY * q11EdgeS001G026082E2LogY) := pow_two q11EdgeS001G026082E2LogY
  have hBridge10 : (q11EdgeS001G026082E2LogY ^ 2) = N3.frac (113497682913974679052489) (3467524724990801236009161) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3467524724990801236009161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3467524724990801236009161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (113497682913974679052489 : Int) * (3467524724990801236009161 : Int) = (113497682913974679052489 : Int) * 1 * 3467524724990801236009161 := rfl
  have hBridge15 : (q11EdgeS001G026082E2LogP0 * (q11EdgeS001G026082E2LogY ^ 2)) = N3.frac (113497682913974679052489) (3467524724990801236009161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3467524724990801236009161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3467524724990801236009161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (113497682913974679052489 : Int) * 3467524724990801236009161 = (113497682913974679052489 : Int) * 3467524724990801236009161 := rfl
  have hBridge19 : (q11EdgeS001G026082E2LogP0 * (q11EdgeS001G026082E2LogY ^ 2)) = q11EdgeS001G026082E2LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G026082E2LogY ^ 2) 0 q11EdgeS001G026082E2LogP0 q11EdgeS001G026082E2LogP1 q11EdgeS001G026082E2LogP0_exact hBridge19
theorem q11EdgeS001G026082E2LogP2_exact : (q11EdgeS001G026082E2LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G026082E2LogP2 := by
  have hBridge1 : q11EdgeS001G026082E2LogP2 = N3.frac (12881724026841139793652629610096274854817095121) (12023727718422531741844736805270409156246075923921) := rfl
  have hBridge2 : q11EdgeS001G026082E2LogP1 = N3.frac (113497682913974679052489) (3467524724990801236009161) := rfl
  have hBridge3 : q11EdgeS001G026082E2LogY = N3.frac (-336894171683) (1862129083869) := rfl
  have hInt4 : (1862129083869 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1862129083869 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3467524724990801236009161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-336894171683 : Int) * (-336894171683 : Int) * (3467524724990801236009161 : Int) = (113497682913974679052489 : Int) * 1862129083869 * 1862129083869 := rfl
  have hBridge8 : (q11EdgeS001G026082E2LogY * q11EdgeS001G026082E2LogY) = N3.frac (113497682913974679052489) (3467524724990801236009161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G026082E2LogY ^ 2) = (q11EdgeS001G026082E2LogY * q11EdgeS001G026082E2LogY) := pow_two q11EdgeS001G026082E2LogY
  have hBridge10 : (q11EdgeS001G026082E2LogY ^ 2) = N3.frac (113497682913974679052489) (3467524724990801236009161) := hBridge9.trans hBridge8
  have hInt11 : (3467524724990801236009161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3467524724990801236009161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (12023727718422531741844736805270409156246075923921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (113497682913974679052489 : Int) * (113497682913974679052489 : Int) * (12023727718422531741844736805270409156246075923921 : Int) = (12881724026841139793652629610096274854817095121 : Int) * 3467524724990801236009161 * 3467524724990801236009161 := rfl
  have hBridge15 : (q11EdgeS001G026082E2LogP1 * (q11EdgeS001G026082E2LogY ^ 2)) = N3.frac (12881724026841139793652629610096274854817095121) (12023727718422531741844736805270409156246075923921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (12023727718422531741844736805270409156246075923921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (12023727718422531741844736805270409156246075923921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (12881724026841139793652629610096274854817095121 : Int) * 12023727718422531741844736805270409156246075923921 = (12881724026841139793652629610096274854817095121 : Int) * 12023727718422531741844736805270409156246075923921 := rfl
  have hBridge19 : (q11EdgeS001G026082E2LogP1 * (q11EdgeS001G026082E2LogY ^ 2)) = q11EdgeS001G026082E2LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G026082E2LogY ^ 2) 1 q11EdgeS001G026082E2LogP1 q11EdgeS001G026082E2LogP2 q11EdgeS001G026082E2LogP1_exact hBridge19
theorem q11EdgeS001G026082E2LogP3_exact : (q11EdgeS001G026082E2LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G026082E2LogP3 := by
  have hBridge1 : q11EdgeS001G026082E2LogP3 = N3.frac (1462045828983744731892398713293143964879297675338579009782935664806169) (41692573150187363378372064031245384214922899634284621886655139067895040281) := rfl
  have hBridge2 : q11EdgeS001G026082E2LogP2 = N3.frac (12881724026841139793652629610096274854817095121) (12023727718422531741844736805270409156246075923921) := rfl
  have hBridge3 : q11EdgeS001G026082E2LogY = N3.frac (-336894171683) (1862129083869) := rfl
  have hInt4 : (1862129083869 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1862129083869 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3467524724990801236009161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-336894171683 : Int) * (-336894171683 : Int) * (3467524724990801236009161 : Int) = (113497682913974679052489 : Int) * 1862129083869 * 1862129083869 := rfl
  have hBridge8 : (q11EdgeS001G026082E2LogY * q11EdgeS001G026082E2LogY) = N3.frac (113497682913974679052489) (3467524724990801236009161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G026082E2LogY ^ 2) = (q11EdgeS001G026082E2LogY * q11EdgeS001G026082E2LogY) := pow_two q11EdgeS001G026082E2LogY
  have hBridge10 : (q11EdgeS001G026082E2LogY ^ 2) = N3.frac (113497682913974679052489) (3467524724990801236009161) := hBridge9.trans hBridge8
  have hInt11 : (12023727718422531741844736805270409156246075923921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3467524724990801236009161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (41692573150187363378372064031245384214922899634284621886655139067895040281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (12881724026841139793652629610096274854817095121 : Int) * (113497682913974679052489 : Int) * (41692573150187363378372064031245384214922899634284621886655139067895040281 : Int) = (1462045828983744731892398713293143964879297675338579009782935664806169 : Int) * 12023727718422531741844736805270409156246075923921 * 3467524724990801236009161 := rfl
  have hBridge15 : (q11EdgeS001G026082E2LogP2 * (q11EdgeS001G026082E2LogY ^ 2)) = N3.frac (1462045828983744731892398713293143964879297675338579009782935664806169) (41692573150187363378372064031245384214922899634284621886655139067895040281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (41692573150187363378372064031245384214922899634284621886655139067895040281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (41692573150187363378372064031245384214922899634284621886655139067895040281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1462045828983744731892398713293143964879297675338579009782935664806169 : Int) * 41692573150187363378372064031245384214922899634284621886655139067895040281 = (1462045828983744731892398713293143964879297675338579009782935664806169 : Int) * 41692573150187363378372064031245384214922899634284621886655139067895040281 := rfl
  have hBridge19 : (q11EdgeS001G026082E2LogP2 * (q11EdgeS001G026082E2LogY ^ 2)) = q11EdgeS001G026082E2LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G026082E2LogY ^ 2) 2 q11EdgeS001G026082E2LogP2 q11EdgeS001G026082E2LogP3 q11EdgeS001G026082E2LogP2_exact hBridge19
theorem q11EdgeS001G026082E2LogP4_exact : (q11EdgeS001G026082E2LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G026082E2LogP4 := by
  have hBridge1 : q11EdgeS001G026082E2LogP4 = N3.frac (165938813903696310054947038445378380260504100202304482919791943573972318363624419104762004641) (144570028246762300756485297828755521422062820013683222012114280404224611926669349001685573780014241) := rfl
  have hBridge2 : q11EdgeS001G026082E2LogP3 = N3.frac (1462045828983744731892398713293143964879297675338579009782935664806169) (41692573150187363378372064031245384214922899634284621886655139067895040281) := rfl
  have hBridge3 : q11EdgeS001G026082E2LogY = N3.frac (-336894171683) (1862129083869) := rfl
  have hInt4 : (1862129083869 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1862129083869 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3467524724990801236009161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-336894171683 : Int) * (-336894171683 : Int) * (3467524724990801236009161 : Int) = (113497682913974679052489 : Int) * 1862129083869 * 1862129083869 := rfl
  have hBridge8 : (q11EdgeS001G026082E2LogY * q11EdgeS001G026082E2LogY) = N3.frac (113497682913974679052489) (3467524724990801236009161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G026082E2LogY ^ 2) = (q11EdgeS001G026082E2LogY * q11EdgeS001G026082E2LogY) := pow_two q11EdgeS001G026082E2LogY
  have hBridge10 : (q11EdgeS001G026082E2LogY ^ 2) = N3.frac (113497682913974679052489) (3467524724990801236009161) := hBridge9.trans hBridge8
  have hInt11 : (41692573150187363378372064031245384214922899634284621886655139067895040281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3467524724990801236009161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (144570028246762300756485297828755521422062820013683222012114280404224611926669349001685573780014241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1462045828983744731892398713293143964879297675338579009782935664806169 : Int) * (113497682913974679052489 : Int) * (144570028246762300756485297828755521422062820013683222012114280404224611926669349001685573780014241 : Int) = (165938813903696310054947038445378380260504100202304482919791943573972318363624419104762004641 : Int) * 41692573150187363378372064031245384214922899634284621886655139067895040281 * 3467524724990801236009161 := rfl
  have hBridge15 : (q11EdgeS001G026082E2LogP3 * (q11EdgeS001G026082E2LogY ^ 2)) = N3.frac (165938813903696310054947038445378380260504100202304482919791943573972318363624419104762004641) (144570028246762300756485297828755521422062820013683222012114280404224611926669349001685573780014241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (144570028246762300756485297828755521422062820013683222012114280404224611926669349001685573780014241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (144570028246762300756485297828755521422062820013683222012114280404224611926669349001685573780014241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (165938813903696310054947038445378380260504100202304482919791943573972318363624419104762004641 : Int) * 144570028246762300756485297828755521422062820013683222012114280404224611926669349001685573780014241 = (165938813903696310054947038445378380260504100202304482919791943573972318363624419104762004641 : Int) * 144570028246762300756485297828755521422062820013683222012114280404224611926669349001685573780014241 := rfl
  have hBridge19 : (q11EdgeS001G026082E2LogP3 * (q11EdgeS001G026082E2LogY ^ 2)) = q11EdgeS001G026082E2LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G026082E2LogY ^ 2) 3 q11EdgeS001G026082E2LogP3 q11EdgeS001G026082E2LogP4 q11EdgeS001G026082E2LogP3_exact hBridge19
theorem q11EdgeS001G026082E2LogP5_exact : (q11EdgeS001G026082E2LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G026082E2LogP5 := by
  have hBridge1 : q11EdgeS001G026082E2LogP5 = N3.frac (18833670883562776603171315795261137216071250757550927031683652070317238045221826444520669434851344859544338100601449) (501300147438266813501008080180211246224303716258822139701937685591328143899640546677676878780371168230406227621800586461801) := rfl
  have hBridge2 : q11EdgeS001G026082E2LogP4 = N3.frac (165938813903696310054947038445378380260504100202304482919791943573972318363624419104762004641) (144570028246762300756485297828755521422062820013683222012114280404224611926669349001685573780014241) := rfl
  have hBridge3 : q11EdgeS001G026082E2LogY = N3.frac (-336894171683) (1862129083869) := rfl
  have hInt4 : (1862129083869 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1862129083869 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3467524724990801236009161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-336894171683 : Int) * (-336894171683 : Int) * (3467524724990801236009161 : Int) = (113497682913974679052489 : Int) * 1862129083869 * 1862129083869 := rfl
  have hBridge8 : (q11EdgeS001G026082E2LogY * q11EdgeS001G026082E2LogY) = N3.frac (113497682913974679052489) (3467524724990801236009161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G026082E2LogY ^ 2) = (q11EdgeS001G026082E2LogY * q11EdgeS001G026082E2LogY) := pow_two q11EdgeS001G026082E2LogY
  have hBridge10 : (q11EdgeS001G026082E2LogY ^ 2) = N3.frac (113497682913974679052489) (3467524724990801236009161) := hBridge9.trans hBridge8
  have hInt11 : (144570028246762300756485297828755521422062820013683222012114280404224611926669349001685573780014241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3467524724990801236009161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (501300147438266813501008080180211246224303716258822139701937685591328143899640546677676878780371168230406227621800586461801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (165938813903696310054947038445378380260504100202304482919791943573972318363624419104762004641 : Int) * (113497682913974679052489 : Int) * (501300147438266813501008080180211246224303716258822139701937685591328143899640546677676878780371168230406227621800586461801 : Int) = (18833670883562776603171315795261137216071250757550927031683652070317238045221826444520669434851344859544338100601449 : Int) * 144570028246762300756485297828755521422062820013683222012114280404224611926669349001685573780014241 * 3467524724990801236009161 := rfl
  have hBridge15 : (q11EdgeS001G026082E2LogP4 * (q11EdgeS001G026082E2LogY ^ 2)) = N3.frac (18833670883562776603171315795261137216071250757550927031683652070317238045221826444520669434851344859544338100601449) (501300147438266813501008080180211246224303716258822139701937685591328143899640546677676878780371168230406227621800586461801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (501300147438266813501008080180211246224303716258822139701937685591328143899640546677676878780371168230406227621800586461801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (501300147438266813501008080180211246224303716258822139701937685591328143899640546677676878780371168230406227621800586461801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (18833670883562776603171315795261137216071250757550927031683652070317238045221826444520669434851344859544338100601449 : Int) * 501300147438266813501008080180211246224303716258822139701937685591328143899640546677676878780371168230406227621800586461801 = (18833670883562776603171315795261137216071250757550927031683652070317238045221826444520669434851344859544338100601449 : Int) * 501300147438266813501008080180211246224303716258822139701937685591328143899640546677676878780371168230406227621800586461801 := rfl
  have hBridge19 : (q11EdgeS001G026082E2LogP4 * (q11EdgeS001G026082E2LogY ^ 2)) = q11EdgeS001G026082E2LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G026082E2LogY ^ 2) 4 q11EdgeS001G026082E2LogP4 q11EdgeS001G026082E2LogP5 q11EdgeS001G026082E2LogP4_exact hBridge19
theorem q11EdgeS001G026082E2LogP6_exact : (q11EdgeS001G026082E2LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G026082E2LogP6 := by
  have hBridge1 : q11EdgeS001G026082E2LogP6 = N3.frac (2137578006048765347128273864891665975813306910833911098642714308224086862256814761326485398124016259970712699328796009438519819272340456561) (1738270655883724245216851920113919127192647926335217923070346033760760499069710137312772506784310543888025046750122658335930762131044612758612558961) := rfl
  have hBridge2 : q11EdgeS001G026082E2LogP5 = N3.frac (18833670883562776603171315795261137216071250757550927031683652070317238045221826444520669434851344859544338100601449) (501300147438266813501008080180211246224303716258822139701937685591328143899640546677676878780371168230406227621800586461801) := rfl
  have hBridge3 : q11EdgeS001G026082E2LogY = N3.frac (-336894171683) (1862129083869) := rfl
  have hInt4 : (1862129083869 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1862129083869 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3467524724990801236009161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-336894171683 : Int) * (-336894171683 : Int) * (3467524724990801236009161 : Int) = (113497682913974679052489 : Int) * 1862129083869 * 1862129083869 := rfl
  have hBridge8 : (q11EdgeS001G026082E2LogY * q11EdgeS001G026082E2LogY) = N3.frac (113497682913974679052489) (3467524724990801236009161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G026082E2LogY ^ 2) = (q11EdgeS001G026082E2LogY * q11EdgeS001G026082E2LogY) := pow_two q11EdgeS001G026082E2LogY
  have hBridge10 : (q11EdgeS001G026082E2LogY ^ 2) = N3.frac (113497682913974679052489) (3467524724990801236009161) := hBridge9.trans hBridge8
  have hInt11 : (501300147438266813501008080180211246224303716258822139701937685591328143899640546677676878780371168230406227621800586461801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3467524724990801236009161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1738270655883724245216851920113919127192647926335217923070346033760760499069710137312772506784310543888025046750122658335930762131044612758612558961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (18833670883562776603171315795261137216071250757550927031683652070317238045221826444520669434851344859544338100601449 : Int) * (113497682913974679052489 : Int) * (1738270655883724245216851920113919127192647926335217923070346033760760499069710137312772506784310543888025046750122658335930762131044612758612558961 : Int) = (2137578006048765347128273864891665975813306910833911098642714308224086862256814761326485398124016259970712699328796009438519819272340456561 : Int) * 501300147438266813501008080180211246224303716258822139701937685591328143899640546677676878780371168230406227621800586461801 * 3467524724990801236009161 := rfl
  have hBridge15 : (q11EdgeS001G026082E2LogP5 * (q11EdgeS001G026082E2LogY ^ 2)) = N3.frac (2137578006048765347128273864891665975813306910833911098642714308224086862256814761326485398124016259970712699328796009438519819272340456561) (1738270655883724245216851920113919127192647926335217923070346033760760499069710137312772506784310543888025046750122658335930762131044612758612558961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1738270655883724245216851920113919127192647926335217923070346033760760499069710137312772506784310543888025046750122658335930762131044612758612558961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1738270655883724245216851920113919127192647926335217923070346033760760499069710137312772506784310543888025046750122658335930762131044612758612558961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2137578006048765347128273864891665975813306910833911098642714308224086862256814761326485398124016259970712699328796009438519819272340456561 : Int) * 1738270655883724245216851920113919127192647926335217923070346033760760499069710137312772506784310543888025046750122658335930762131044612758612558961 = (2137578006048765347128273864891665975813306910833911098642714308224086862256814761326485398124016259970712699328796009438519819272340456561 : Int) * 1738270655883724245216851920113919127192647926335217923070346033760760499069710137312772506784310543888025046750122658335930762131044612758612558961 := rfl
  have hBridge19 : (q11EdgeS001G026082E2LogP5 * (q11EdgeS001G026082E2LogY ^ 2)) = q11EdgeS001G026082E2LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G026082E2LogY ^ 2) 5 q11EdgeS001G026082E2LogP5 q11EdgeS001G026082E2LogP6 q11EdgeS001G026082E2LogP5_exact hBridge19
def q11EdgeS001G026082E2LogPositive : QI := ⟨((-963259712335 : Rat) / 549755813888), ((-240814927957 : Rat) / 137438953472)⟩
theorem q11EdgeS001G026082E2LogPositive_exact : logPos q11EdgeS001G026082E2LogArgument q11EdgeS001G026082E2LogK = q11EdgeS001G026082E2LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G026082E2LogArgument q11EdgeS001G026082E2LogK q11EdgeS001G026082E2LogDown q11EdgeS001G026082E2LogUp q11EdgeS001G026082E2LogY q11EdgeS001G026082E2LogH0 q11EdgeS001G026082E2LogP6 q11EdgeS001G026082E2LogPositive
    q11EdgeS001G026082E2LogDown_exact q11EdgeS001G026082E2LogUp_exact q11EdgeS001G026082E2LogY_exact q11EdgeS001G026082E2LogH0_exact q11EdgeS001G026082E2LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G026082E2LogDown = N3.frac (762617456093) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G026082E2LogUp = N3.frac (381308728047) (549755813888) := rfl
  have hBridge6 : q11EdgeS001G026082E2LogY = N3.frac (-336894171683) (1862129083869) := rfl
  have hBridge7 : q11EdgeS001G026082E2LogH0 = N3.frac (195148643403590356011753040022764978084157874564032908258902868656674699631455950132501665919769687820550521212800720723482092) (193000556763732723197888110869381329796356930759646523785246008952661335401361610470905598330442899768706397634393225787793385) := rfl
  have hBridge8 : q11EdgeS001G026082E2LogP6 = N3.frac (2137578006048765347128273864891665975813306910833911098642714308224086862256814761326485398124016259970712699328796009438519819272340456561) (1738270655883724245216851920113919127192647926335217923070346033760760499069710137312772506784310543888025046750122658335930762131044612758612558961) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (762617456093 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 762617456092 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G026082E2LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1862129083869 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1862129083868 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-336894171683 : Int) * 1 < (0 : Int) * 1862129083869 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 336894171682 rfl
  have hBridge16 : q11EdgeS001G026082E2LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS001G026082E2LogY) = N3.frac (336894171683) (1862129083869) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-336894171683) (1862129083869))
  have hInt18 : (1862129083869 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (193000556763732723197888110869381329796356930759646523785246008952661335401361610470905598330442899768706397634393225787793385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (359391949952656547333259951888768156776503083809189247570490668749807824680355633121373879497850932879317036222171886341923361813108406565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-336894171683 : Int) * (195148643403590356011753040022764978084157874564032908258902868656674699631455950132501665919769687820550521212800720723482092 : Int) * (359391949952656547333259951888768156776503083809189247570490668749807824680355633121373879497850932879317036222171886341923361813108406565 : Int) = (-65744440574513714856826619831226554755044015415851681371836611646442965841522177691190902836658399312435861389040419384682911871824000836 : Int) * 1862129083869 * 193000556763732723197888110869381329796356930759646523785246008952661335401361610470905598330442899768706397634393225787793385 := rfl
  have hBridge22 : (q11EdgeS001G026082E2LogY * q11EdgeS001G026082E2LogH0) = N3.frac (-65744440574513714856826619831226554755044015415851681371836611646442965841522177691190902836658399312435861389040419384682911871824000836) (359391949952656547333259951888768156776503083809189247570490668749807824680355633121373879497850932879317036222171886341923361813108406565) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (359391949952656547333259951888768156776503083809189247570490668749807824680355633121373879497850932879317036222171886341923361813108406565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (359391949952656547333259951888768156776503083809189247570490668749807824680355633121373879497850932879317036222171886341923361813108406565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-65744440574513714856826619831226554755044015415851681371836611646442965841522177691190902836658399312435861389040419384682911871824000836 : Int) * (359391949952656547333259951888768156776503083809189247570490668749807824680355633121373879497850932879317036222171886341923361813108406565 : Int) = (-131488881149027429713653239662453109510088030831703362743673223292885931683044355382381805673316798624871722778080838769365823743648001672 : Int) * 1 * 359391949952656547333259951888768156776503083809189247570490668749807824680355633121373879497850932879317036222171886341923361813108406565 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS001G026082E2LogY * q11EdgeS001G026082E2LogH0)) = N3.frac (-131488881149027429713653239662453109510088030831703362743673223292885931683044355382381805673316798624871722778080838769365823743648001672) (359391949952656547333259951888768156776503083809189247570490668749807824680355633121373879497850932879317036222171886341923361813108406565) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1862129083869 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1738270655883724245216851920113919127192647926335217923070346033760760499069710137312772506784310543888025046750122658335930762131044612758612558961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3236884343957125183333479971241965798434401568938861949677452379487742692853402564761615261570678780273005197624531801530465646132497062880163073257564676500109 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (336894171683 : Int) * (2137578006048765347128273864891665975813306910833911098642714308224086862256814761326485398124016259970712699328796009438519819272340456561 : Int) * (3236884343957125183333479971241965798434401568938861949677452379487742692853402564761615261570678780273005197624531801530465646132497062880163073257564676500109 : Int) = (720137571755597565325613786462254863451537943974450018364497742431966098209052125039053640530584940012056844679543761669465984427333997905888137762163 : Int) * 1862129083869 * 1738270655883724245216851920113919127192647926335217923070346033760760499069710137312772506784310543888025046750122658335930762131044612758612558961 := rfl
  have hBridge32 : ((-q11EdgeS001G026082E2LogY) * q11EdgeS001G026082E2LogP6) = N3.frac (720137571755597565325613786462254863451537943974450018364497742431966098209052125039053640530584940012056844679543761669465984427333997905888137762163) (3236884343957125183333479971241965798434401568938861949677452379487742692853402564761615261570678780273005197624531801530465646132497062880163073257564676500109) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1862129083869 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1862129083869 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3467524724990801236009161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-336894171683 : Int) * (-336894171683 : Int) * (3467524724990801236009161 : Int) = (113497682913974679052489 : Int) * 1862129083869 * 1862129083869 := rfl
  have hBridge37 : (q11EdgeS001G026082E2LogY * q11EdgeS001G026082E2LogY) = N3.frac (113497682913974679052489) (3467524724990801236009161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS001G026082E2LogY ^ 2) = (q11EdgeS001G026082E2LogY * q11EdgeS001G026082E2LogY) := pow_two q11EdgeS001G026082E2LogY
  have hBridge39 : (q11EdgeS001G026082E2LogY ^ 2) = N3.frac (113497682913974679052489) (3467524724990801236009161) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3467524724990801236009161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3467524724990801236009161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3467524724990801236009161 - (113497682913974679052489 : Int) * 1) * (3467524724990801236009161 : Int) = (3354027042076826556956672 : Int) * 1 * 3467524724990801236009161 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS001G026082E2LogY ^ 2)) = N3.frac (3354027042076826556956672) (3467524724990801236009161) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (3236884343957125183333479971241965798434401568938861949677452379487742692853402564761615261570678780273005197624531801530465646132497062880163073257564676500109 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3467524724990801236009161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (3130935893106315650927049469553559908321119767671042878387502943980510746605321583252931260853925400420327663901119911552104203525004620392425640658459183546368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3354027042076826556956672 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (720137571755597565325613786462254863451537943974450018364497742431966098209052125039053640530584940012056844679543761669465984427333997905888137762163 : Int) * 3467524724990801236009161 * (3130935893106315650927049469553559908321119767671042878387502943980510746605321583252931260853925400420327663901119911552104203525004620392425640658459183546368 : Int) = (720137571755597565325613786462254863451537943974450018364497742431966098209052125039053640530584940012056844679543761669465984427333997905888137762163 : Int) * 3236884343957125183333479971241965798434401568938861949677452379487742692853402564761615261570678780273005197624531801530465646132497062880163073257564676500109 * (3354027042076826556956672 : Int) := rfl
  have hBridge50 : (((-q11EdgeS001G026082E2LogY) * q11EdgeS001G026082E2LogP6) / ((1 : Rat) - (q11EdgeS001G026082E2LogY ^ 2))) = N3.frac (720137571755597565325613786462254863451537943974450018364497742431966098209052125039053640530584940012056844679543761669465984427333997905888137762163) (3130935893106315650927049469553559908321119767671042878387502943980510746605321583252931260853925400420327663901119911552104203525004620392425640658459183546368) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (3130935893106315650927049469553559908321119767671042878387502943980510746605321583252931260853925400420327663901119911552104203525004620392425640658459183546368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (1565467946553157825463524734776779954160559883835521439193751471990255373302660791626465630426962700210163831950559955776052101762502310196212820329229591773184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (720137571755597565325613786462254863451537943974450018364497742431966098209052125039053640530584940012056844679543761669465984427333997905888137762163 : Int) * (1565467946553157825463524734776779954160559883835521439193751471990255373302660791626465630426962700210163831950559955776052101762502310196212820329229591773184 : Int) = (720137571755597565325613786462254863451537943974450018364497742431966098209052125039053640530584940012056844679543761669465984427333997905888137762163 : Int) * 1 * 3130935893106315650927049469553559908321119767671042878387502943980510746605321583252931260853925400420327663901119911552104203525004620392425640658459183546368 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS001G026082E2LogY) * q11EdgeS001G026082E2LogP6) / ((1 : Rat) - (q11EdgeS001G026082E2LogY ^ 2)))) = N3.frac (720137571755597565325613786462254863451537943974450018364497742431966098209052125039053640530584940012056844679543761669465984427333997905888137762163) (1565467946553157825463524734776779954160559883835521439193751471990255373302660791626465630426962700210163831950559955776052101762502310196212820329229591773184) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (-2 : Rat) = N3.frac (-2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (-2 : Int)
  have hBridge61 : (q11EdgeS001G026082E2LogK : Rat) = (-2 : Rat) := by simp only [q11EdgeS001G026082E2LogK, Int.cast_ofNat, Int.cast_neg]
  have hBridge62 : (q11EdgeS001G026082E2LogK : Rat) = N3.frac (-2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (-2 : Int) * 1 < (0 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1 rfl
  have hBridge66 : (q11EdgeS001G026082E2LogK : Rat) < (0 : Rat) := by simpa only [hBridge62, hBridge1] using N3.lt hInt63 hInt64 hInt65
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((381308728047 : Int) * 1099511627776 - (762617456093 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS001G026082E2LogUp - q11EdgeS001G026082E2LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (762617456093 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (762617456093 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (762617456093 : Int) = (1 : Int) * 1099511627776 * (762617456093 : Int) := rfl
  have hBridge77 : ((q11EdgeS001G026082E2LogUp - q11EdgeS001G026082E2LogDown) / q11EdgeS001G026082E2LogDown) = N3.frac (1) (762617456093) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (359391949952656547333259951888768156776503083809189247570490668749807824680355633121373879497850932879317036222171886341923361813108406565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (1565467946553157825463524734776779954160559883835521439193751471990255373302660791626465630426962700210163831950559955776052101762502310196212820329229591773184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (602705159422965762803457022889060282351815555276675754089594316716248318721524404776189267714380639580913075300965582973780059178563389425541935826753392832675840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-131488881149027429713653239662453109510088030831703362743673223292885931683044355382381805673316798624871722778080838769365823743648001672 : Int) * 1565467946553157825463524734776779954160559883835521439193751471990255373302660791626465630426962700210163831950559955776052101762502310196212820329229591773184 - (720137571755597565325613786462254863451537943974450018364497742431966098209052125039053640530584940012056844679543761669465984427333997905888137762163 : Int) * 359391949952656547333259951888768156776503083809189247570490668749807824680355633121373879497850932879317036222171886341923361813108406565) * (602705159422965762803457022889060282351815555276675754089594316716248318721524404776189267714380639580913075300965582973780059178563389425541935826753392832675840 : Int) = (-220508631830384899763961119410265855375143909538628149135899170540674703368317995882524157165757365194277366660246013637311827209041844037845318394379544382210547 : Int) * 359391949952656547333259951888768156776503083809189247570490668749807824680355633121373879497850932879317036222171886341923361813108406565 * 1565467946553157825463524734776779954160559883835521439193751471990255373302660791626465630426962700210163831950559955776052101762502310196212820329229591773184 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS001G026082E2LogY * q11EdgeS001G026082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS001G026082E2LogY) * q11EdgeS001G026082E2LogP6) / ((1 : Rat) - (q11EdgeS001G026082E2LogY ^ 2))))) = N3.frac (-220508631830384899763961119410265855375143909538628149135899170540674703368317995882524157165757365194277366660246013637311827209041844037845318394379544382210547) (602705159422965762803457022889060282351815555276675754089594316716248318721524404776189267714380639580913075300965582973780059178563389425541935826753392832675840) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (-2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (-346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS001G026082E2LogK : Rat) * L2.hi) = N3.frac (-346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (602705159422965762803457022889060282351815555276675754089594316716248318721524404776189267714380639580913075300965582973780059178563389425541935826753392832675840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (57478443090721679954858495987802532420331531074206900986632758781075317260887566068285872241437972982493693857285078332307821195465411131433671553302134784000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-220508631830384899763961119410265855375143909538628149135899170540674703368317995882524157165757365194277366660246013637311827209041844037845318394379544382210547 : Int) * 250000000000000000000 + (-346573590279972654709 : Int) * 602705159422965762803457022889060282351815555276675754089594316716248318721524404776189267714380639580913075300965582973780059178563389425541935826753392832675840) * (57478443090721679954858495987802532420331531074206900986632758781075317260887566068285872241437972982493693857285078332307821195465411131433671553302134784000000000000000000000 : Int) = (-100711383414869980351765302993790178880961731506007728409383590882947559843730697431126111155397080405903752933211910577840553740844207700404720304843285277815412910882029863299 : Int) * 602705159422965762803457022889060282351815555276675754089594316716248318721524404776189267714380639580913075300965582973780059178563389425541935826753392832675840 * 250000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS001G026082E2LogY * q11EdgeS001G026082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS001G026082E2LogY) * q11EdgeS001G026082E2LogP6) / ((1 : Rat) - (q11EdgeS001G026082E2LogY ^ 2))))) + ((q11EdgeS001G026082E2LogK : Rat) * L2.hi)) = N3.frac (-100711383414869980351765302993790178880961731506007728409383590882947559843730697431126111155397080405903752933211910577840553740844207700404720304843285277815412910882029863299) (57478443090721679954858495987802532420331531074206900986632758781075317260887566068285872241437972982493693857285078332307821195465411131433671553302134784000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (359391949952656547333259951888768156776503083809189247570490668749807824680355633121373879497850932879317036222171886341923361813108406565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1565467946553157825463524734776779954160559883835521439193751471990255373302660791626465630426962700210163831950559955776052101762502310196212820329229591773184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (200901719807655254267819007629686760783938518425558584696531438905416106240508134925396422571460213193637691766988527657926686392854463141847311942251130944225280 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-131488881149027429713653239662453109510088030831703362743673223292885931683044355382381805673316798624871722778080838769365823743648001672 : Int) * 1565467946553157825463524734776779954160559883835521439193751471990255373302660791626465630426962700210163831950559955776052101762502310196212820329229591773184 + (720137571755597565325613786462254863451537943974450018364497742431966098209052125039053640530584940012056844679543761669465984427333997905888137762163 : Int) * 359391949952656547333259951888768156776503083809189247570490668749807824680355633121373879497850932879317036222171886341923361813108406565) * (200901719807655254267819007629686760783938518425558584696531438905416106240508134925396422571460213193637691766988527657926686392854463141847311942251130944225280 : Int) = (-73502877091959656504050331369847746599735888226981310758524218800003813898568033420518006961895353995242320950320747744687710241184345342932713335615226101781679 : Int) * 359391949952656547333259951888768156776503083809189247570490668749807824680355633121373879497850932879317036222171886341923361813108406565 * 1565467946553157825463524734776779954160559883835521439193751471990255373302660791626465630426962700210163831950559955776052101762502310196212820329229591773184 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS001G026082E2LogY * q11EdgeS001G026082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS001G026082E2LogY) * q11EdgeS001G026082E2LogP6) / ((1 : Rat) - (q11EdgeS001G026082E2LogY ^ 2))))) = N3.frac (-73502877091959656504050331369847746599735888226981310758524218800003813898568033420518006961895353995242320950320747744687710241184345342932713335615226101781679) (200901719807655254267819007629686760783938518425558584696531438905416106240508134925396422571460213193637691766988527657926686392854463141847311942251130944225280) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (200901719807655254267819007629686760783938518425558584696531438905416106240508134925396422571460213193637691766988527657926686392854463141847311942251130944225280 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (762617456093 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (200901719807655254267819007629686760783938518425558584696531438905416106240508134925396422571460213193637691766988527657926686392854463141847311942251130944225280 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-73502877091959656504050331369847746599735888226981310758524218800003813898568033420518006961895353995242320950320747744687710241184345342932713335615226101781679 : Int) * 762617456093 + (1 : Int) * 200901719807655254267819007629686760783938518425558584696531438905416106240508134925396422571460213193637691766988527657926686392854463141847311942251130944225280) * (200901719807655254267819007629686760783938518425558584696531438905416106240508134925396422571460213193637691766988527657926686392854463141847311942251130944225280 : Int) = (-73502877091696219418782307285518508838638707612482105378052135186548435999567953409717020662519452092559540848518122415981171464961763597827531320417470931948719 : Int) * 200901719807655254267819007629686760783938518425558584696531438905416106240508134925396422571460213193637691766988527657926686392854463141847311942251130944225280 * 762617456093 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS001G026082E2LogY * q11EdgeS001G026082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS001G026082E2LogY) * q11EdgeS001G026082E2LogP6) / ((1 : Rat) - (q11EdgeS001G026082E2LogY ^ 2))))) + ((q11EdgeS001G026082E2LogUp - q11EdgeS001G026082E2LogDown) / q11EdgeS001G026082E2LogDown)) = N3.frac (-73502877091696219418782307285518508838638707612482105378052135186548435999567953409717020662519452092559540848518122415981171464961763597827531320417470931948719) (200901719807655254267819007629686760783938518425558584696531438905416106240508134925396422571460213193637691766988527657926686392854463141847311942251130944225280) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (-2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (-693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS001G026082E2LogK : Rat) * L2.lo) = N3.frac (-693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (200901719807655254267819007629686760783938518425558584696531438905416106240508134925396422571460213193637691766988527657926686392854463141847311942251130944225280 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (19159481030240559984952831995934177473443843691402300328877586260358439086962522022761957413812657660831231285761692777435940398488470377144557184434044928000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-73502877091696219418782307285518508838638707612482105378052135186548435999567953409717020662519452092559540848518122415981171464961763597827531320417470931948719 : Int) * 500000000000000000000 + (-693147180559945309417 : Int) * 200901719807655254267819007629686760783938518425558584696531438905416106240508134925396422571460213193637691766988527657926686392854463141847311942251130944225280) * (19159481030240559984952831995934177473443843691402300328877586260358439086962522022761957413812657660831231285761692777435940398488470377144557184434044928000000000000000000000 : Int) = (-33570461120637601333125652810656517210578873475693882137283696678326716684634026642119068765423279829370441872496150836695582893016690410813824826311406093263316797026216083327 : Int) * 200901719807655254267819007629686760783938518425558584696531438905416106240508134925396422571460213193637691766988527657926686392854463141847311942251130944225280 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS001G026082E2LogY * q11EdgeS001G026082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS001G026082E2LogY) * q11EdgeS001G026082E2LogP6) / ((1 : Rat) - (q11EdgeS001G026082E2LogY ^ 2))))) + ((q11EdgeS001G026082E2LogUp - q11EdgeS001G026082E2LogDown) / q11EdgeS001G026082E2LogDown)) + ((q11EdgeS001G026082E2LogK : Rat) * L2.lo)) = N3.frac (-33570461120637601333125652810656517210578873475693882137283696678326716684634026642119068765423279829370441872496150836695582893016690410813824826311406093263316797026216083327) (19159481030240559984952831995934177473443843691402300328877586260358439086962522022761957413812657660831231285761692777435940398488470377144557184434044928000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (57478443090721679954858495987802532420331531074206900986632758781075317260887566068285872241437972982493693857285078332307821195465411131433671553302134784000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (-1926519424670 : Int) * 57478443090721679954858495987802532420331531074206900986632758781075317260887566068285872241437972982493693857285078332307821195465411131433671553302134784000000000000000000000 ≤ (-100711383414869980351765302993790178880961731506007728409383590882947559843730697431126111155397080405903752933211910577840553740844207700404720304843285277815412910882029863299 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7925861763255891862752494777672311207284578673926482998406088755322754353500398456851078991564883856799785541126764248434600721582916761134410360113690374532921097073748606976 rfl
  have hInt115 : (-100711383414869980351765302993790178880961731506007728409383590882947559843730697431126111155397080405903752933211910577840553740844207700404720304843285277815412910882029863299 : Int) * 1099511627776 < ((-1926519424670 : Int)+1) * 57478443090721679954858495987802532420331531074206900986632758781075317260887566068285872241437972982493693857285078332307821195465411131433671553302134784000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 49552581327465788092106001210130221213046952400280417988226670025752562907387167611434793249873089125693908316158314083873220473882494370299261193188444409467078902926251393023 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS001G026082E2LogY * q11EdgeS001G026082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS001G026082E2LogY) * q11EdgeS001G026082E2LogP6) / ((1 : Rat) - (q11EdgeS001G026082E2LogY ^ 2))))) + ((q11EdgeS001G026082E2LogK : Rat) * L2.hi))) = N3.frac (-1926519424670) 1099511627776 := root129_rdn_cert (-1926519424670 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (19159481030240559984952831995934177473443843691402300328877586260358439086962522022761957413812657660831231285761692777435940398488470377144557184434044928000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((-1926519423656 : Int)-1) * 19159481030240559984952831995934177473443843691402300328877586260358439086962522022761957413812657660831231285761692777435940398488470377144557184434044928000000000000000000000 < (-33570461120637601333125652810656517210578873475693882137283696678326716684634026642119068765423279829370441872496150836695582893016690410813824826311406093263316797026216083327 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3098061499132337349483796020850028818623875863781802117389494179642549936847331883710376880187403662651189085002771043890328205891044668180298940489742408942558075218976309247 rfl
  have hInt119 : (-33570461120637601333125652810656517210578873475693882137283696678326716684634026642119068765423279829370441872496150836695582893016690410813824826311406093263316797026216083327 : Int) * 1099511627776 ≤ (-1926519423656 : Int) * 19159481030240559984952831995934177473443843691402300328877586260358439086962522022761957413812657660831231285761692777435940398488470377144557184434044928000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 16061419531108222635469035975084148654819967827620498211488092080715889150115190139051580533625253998180042200758921733545612192597425708964258243944302519057441924781023690752 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS001G026082E2LogY * q11EdgeS001G026082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS001G026082E2LogY) * q11EdgeS001G026082E2LogP6) / ((1 : Rat) - (q11EdgeS001G026082E2LogY ^ 2))))) + ((q11EdgeS001G026082E2LogUp - q11EdgeS001G026082E2LogDown) / q11EdgeS001G026082E2LogDown)) + ((q11EdgeS001G026082E2LogK : Rat) * L2.lo))) = N3.frac (-1926519423656) 1099511627776 := root129_rup_cert (-1926519423656 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS001G026082E2LogPositive.lo = N3.frac (-963259712335) (549755813888) := rfl
  have hBridge122 : q11EdgeS001G026082E2LogPositive.hi = N3.frac (-240814927957) (137438953472) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (-1926519424670 : Int) * 549755813888 = (-963259712335 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS001G026082E2LogY * q11EdgeS001G026082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS001G026082E2LogY) * q11EdgeS001G026082E2LogP6) / ((1 : Rat) - (q11EdgeS001G026082E2LogY ^ 2))))) + ((q11EdgeS001G026082E2LogK : Rat) * L2.hi))) = q11EdgeS001G026082E2LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (-1926519423656 : Int) * 137438953472 = (-240814927957 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS001G026082E2LogY * q11EdgeS001G026082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS001G026082E2LogY) * q11EdgeS001G026082E2LogP6) / ((1 : Rat) - (q11EdgeS001G026082E2LogY ^ 2))))) + ((q11EdgeS001G026082E2LogUp - q11EdgeS001G026082E2LogDown) / q11EdgeS001G026082E2LogDown)) + ((q11EdgeS001G026082E2LogK : Rat) * L2.lo))) = q11EdgeS001G026082E2LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_neg (not_le_of_gt hBridge66), abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS001G026082E2LogValue : QI := ⟨((-963259712335 : Rat) / 549755813888), ((-240814927957 : Rat) / 137438953472)⟩
theorem q11EdgeS001G026082E2LogValue_exact : logI q11EdgeS001G026082E2LogArgument = q11EdgeS001G026082E2LogValue := by
  refine q11LogI082_exact q11EdgeS001G026082E2LogArgument q11EdgeS001G026082E2LogK q11EdgeS001G026082E2LogPositive q11EdgeS001G026082E2LogValue q11EdgeS001G026082E2LogK_exact q11EdgeS001G026082E2LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G026082E2LogArgument = N3.frac (4357601820812811549189123866578219681287361) (25130470502197057979084271764086584025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25130470502197057979084271764086584025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25130470502197057979084271764086584024999999 rfl
  have hInt7 : (0 : Int) * 25130470502197057979084271764086584025000000 < (4357601820812811549189123866578219681287361 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4357601820812811549189123866578219681287360 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G026082E2LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G026082E2LogPositive.lo = N3.frac (-963259712335) (549755813888) := rfl
  have hBridge10 : q11EdgeS001G026082E2LogPositive.hi = N3.frac (-240814927957) (137438953472) := rfl
  have hBridge11 : q11EdgeS001G026082E2LogValue.lo = N3.frac (-963259712335) (549755813888) := rfl
  have hBridge12 : q11EdgeS001G026082E2LogValue.hi = N3.frac (-240814927957) (137438953472) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (-963259712335 : Int) * 549755813888 = (-963259712335 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS001G026082E2LogPositive.lo = q11EdgeS001G026082E2LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (-240814927957 : Int) * 137438953472 = (-240814927957 : Int) * 137438953472 := rfl
  have hBridge20 : q11EdgeS001G026082E2LogPositive.hi = q11EdgeS001G026082E2LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G026082E2AtanMagnitude : Rat := ((2003982739309830288481 : Rat) / 584512618650000000000)
def q11EdgeS001G026082E2AtanReduced : Rat := ((584512618650000000000 : Rat) / 2003982739309830288481)
def q11EdgeS001G026082E2AtanRatio : Rat := ((19651043252362924207 : Rat) / 505908445640548303172)
def q11EdgeS001G026082E2AtanDown : Rat := ((42708420347 : Rat) / 1099511627776)
def q11EdgeS001G026082E2AtanUp : Rat := ((10677105087 : Rat) / 274877906944)
def q11EdgeS001G026082E2AtanIndex : Nat := 1
theorem q11EdgeS001G026082E2AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G026082E2AtanArgument = q11EdgeS001G026082E2AtanMagnitude := by
  have hBridge1 : q11EdgeS001G026082E2AtanArgument = N3.frac (2003982739309830288481) (584512618650000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (584512618650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 584512618649999999999 rfl
  have hInt5 : (0 : Int) * 584512618650000000000 ≤ (2003982739309830288481 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2003982739309830288481 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G026082E2AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G026082E2AtanMagnitude = N3.frac (2003982739309830288481) (584512618650000000000) := rfl
  have hInt8 : (584512618650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (584512618650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2003982739309830288481 : Int) * 584512618650000000000 = (2003982739309830288481 : Int) * 584512618650000000000 := rfl
  have hBridge11 : q11EdgeS001G026082E2AtanArgument = q11EdgeS001G026082E2AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G026082E2AtanReduced_exact : q11AtanPArg082 q11EdgeS001G026082E2AtanMagnitude = q11EdgeS001G026082E2AtanReduced := by
  have hBridge1 : q11EdgeS001G026082E2AtanMagnitude = N3.frac (2003982739309830288481) (584512618650000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (584512618650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 584512618649999999999 rfl
  have hInt5 : (1 : Int) * 584512618650000000000 < (2003982739309830288481 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1419470120659830288480 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G026082E2AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (584512618650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (2003982739309830288481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2003982739309830288481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 584512618650000000000 * (2003982739309830288481 : Int) = (584512618650000000000 : Int) * 1 * (2003982739309830288481 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G026082E2AtanMagnitude) = N3.frac (584512618650000000000) (2003982739309830288481) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G026082E2AtanReduced = N3.frac (584512618650000000000) (2003982739309830288481) := rfl
  have hInt14 : (2003982739309830288481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (2003982739309830288481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (584512618650000000000 : Int) * 2003982739309830288481 = (584512618650000000000 : Int) * 2003982739309830288481 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G026082E2AtanMagnitude) = q11EdgeS001G026082E2AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G026082E2AtanIndex_exact : atIdx q11EdgeS001G026082E2AtanReduced = q11EdgeS001G026082E2AtanIndex := by
  have hBridge1 : q11EdgeS001G026082E2AtanReduced = N3.frac (584512618650000000000) (2003982739309830288481) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (2003982739309830288481 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2003982739309830288480 rfl
  have hInt12 : (1 : Int) * 2003982739309830288481 ≤ (584512618650000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2672118209890169711519 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS001G026082E2AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (2003982739309830288481 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2003982739309830288480 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (584512618650000000000 : Int) * 8 < (3 : Int) * 2003982739309830288481 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1335847268729490865442 rfl
  have hBridge25 : q11EdgeS001G026082E2AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS001G026082E2AtanIndex]
theorem q11EdgeS001G026082E2AtanRatio_exact : (q11EdgeS001G026082E2AtanReduced - (q11EdgeS001G026082E2AtanIndex : Rat) / 4) / (1 + q11EdgeS001G026082E2AtanReduced * ((q11EdgeS001G026082E2AtanIndex : Rat) / 4)) = q11EdgeS001G026082E2AtanRatio := by
  have hBridge1 : q11EdgeS001G026082E2AtanReduced = N3.frac (584512618650000000000) (2003982739309830288481) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS001G026082E2AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS001G026082E2AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS001G026082E2AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G026082E2AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (2003982739309830288481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (8015930957239321153924 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((584512618650000000000 : Int) * 4 - (1 : Int) * 2003982739309830288481) * (8015930957239321153924 : Int) = (334067735290169711519 : Int) * 2003982739309830288481 * 4 := rfl
  have hBridge16 : (q11EdgeS001G026082E2AtanReduced - ((q11EdgeS001G026082E2AtanIndex : Rat) / (4 : Rat))) = N3.frac (334067735290169711519) (8015930957239321153924) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (2003982739309830288481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2003982739309830288481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (584512618650000000000 : Int) * (1 : Int) * (2003982739309830288481 : Int) = (146128154662500000000 : Int) * 2003982739309830288481 * 4 := rfl
  have hBridge22 : (q11EdgeS001G026082E2AtanReduced * ((q11EdgeS001G026082E2AtanIndex : Rat) / (4 : Rat))) = N3.frac (146128154662500000000) (2003982739309830288481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2003982739309830288481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2003982739309830288481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 2003982739309830288481 + (146128154662500000000 : Int) * 1) * (2003982739309830288481 : Int) = (2150110893972330288481 : Int) * 1 * 2003982739309830288481 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G026082E2AtanReduced * ((q11EdgeS001G026082E2AtanIndex : Rat) / (4 : Rat)))) = N3.frac (2150110893972330288481) (2003982739309830288481) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (8015930957239321153924 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (2003982739309830288481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (505908445640548303172 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2150110893972330288481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (334067735290169711519 : Int) * 2003982739309830288481 * (505908445640548303172 : Int) = (19651043252362924207 : Int) * 8015930957239321153924 * (2150110893972330288481 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G026082E2AtanReduced - ((q11EdgeS001G026082E2AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G026082E2AtanReduced * ((q11EdgeS001G026082E2AtanIndex : Rat) / (4 : Rat))))) = N3.frac (19651043252362924207) (505908445640548303172) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G026082E2AtanRatio = N3.frac (19651043252362924207) (505908445640548303172) := rfl
  have hInt35 : (505908445640548303172 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (505908445640548303172 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (19651043252362924207 : Int) * 505908445640548303172 = (19651043252362924207 : Int) * 505908445640548303172 := rfl
  have hBridge38 : ((q11EdgeS001G026082E2AtanReduced - ((q11EdgeS001G026082E2AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G026082E2AtanReduced * ((q11EdgeS001G026082E2AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G026082E2AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G026082E2AtanDown_exact : rdn q11EdgeS001G026082E2AtanRatio = q11EdgeS001G026082E2AtanDown := by
  have hBridge1 : q11EdgeS001G026082E2AtanRatio = N3.frac (19651043252362924207) (505908445640548303172) := rfl
  have hInt2 : 0 < (505908445640548303172 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (42708420347 : Int) * 505908445640548303172 ≤ (19651043252362924207 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 388203353722514532948 rfl
  have hInt4 : (19651043252362924207 : Int) * 1099511627776 < ((42708420347 : Int)+1) * 505908445640548303172 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 117705091918033770223 rfl
  have hBridge5 : (rdn q11EdgeS001G026082E2AtanRatio) = N3.frac (42708420347) 1099511627776 := root129_rdn_cert (42708420347 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G026082E2AtanDown = N3.frac (42708420347) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (42708420347 : Int) * 1099511627776 = (42708420347 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G026082E2AtanRatio) = q11EdgeS001G026082E2AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G026082E2AtanUp_exact : rup q11EdgeS001G026082E2AtanRatio = q11EdgeS001G026082E2AtanUp := by
  have hBridge1 : q11EdgeS001G026082E2AtanRatio = N3.frac (19651043252362924207) (505908445640548303172) := rfl
  have hInt2 : 0 < (505908445640548303172 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((42708420348 : Int)-1) * 505908445640548303172 < (19651043252362924207 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 388203353722514532947 rfl
  have hInt4 : (19651043252362924207 : Int) * 1099511627776 ≤ (42708420348 : Int) * 505908445640548303172 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 117705091918033770224 rfl
  have hBridge5 : (rup q11EdgeS001G026082E2AtanRatio) = N3.frac (42708420348) 1099511627776 := root129_rup_cert (42708420348 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G026082E2AtanUp = N3.frac (10677105087) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (42708420348 : Int) * 274877906944 = (10677105087 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G026082E2AtanRatio) = q11EdgeS001G026082E2AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G026082E2AtanH0 : Rat := ((8942999947631976150200725045909872035075226191598294448713649428199864291713377736479685946512911248737008211083790759772573 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS001G026082E2AtanH1 : Rat := ((2464834068115196243767812540670967951558527007136478891204312648167418981429835864410932541537305563 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS001G026082E2AtanH2 : Rat := ((1223106995260049439078751031969388763693385542615773956306178660605473221613 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS001G026082E2AtanH3 : Rat := ((144519079630367152146885605984722276770843125892559 : Rat) / (693 * 2 ^ 160))
def q11EdgeS001G026082E2AtanH4 : Rat := ((13281767933244096529364255 : Rat) / (99 * 2 ^ 80))
def q11EdgeS001G026082E2AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G026082E2AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G026082E2AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G026082E2AtanP1 : Rat := ((1824009168536043600409 : Rat) / (1 * 2 ^ 80))
def q11EdgeS001G026082E2AtanP2 : Rat := ((3327009446903549107474831840963443664967281 : Rat) / (1 * 2 ^ 160))
def q11EdgeS001G026082E2AtanP3 : Rat := ((6068495734958104906285244787306786552133718997552511648423217929 : Rat) / (1 * 2 ^ 240))
def q11EdgeS001G026082E2AtanP4 : Rat := ((11068991859785459747803670473912458849050842699317372920809872849619666398450800532961 : Rat) / (1 * 2 ^ 320))
def q11EdgeS001G026082E2AtanP5 : Rat := ((20189942638699511342506173549987254420992906931808021522069742849654801506339423771579195283984710517581049 : Rat) / (1 * 2 ^ 400))
def q11EdgeS001G026082E2AtanP6 : Rat := ((36826640485204709829950920569281800778084566702478322536573950593850028793513062461450011392586189403599936001008987399427049041 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS001G026082E2AtanH6_exact : hsum (-q11EdgeS001G026082E2AtanDown ^ 2) 6 0 = q11EdgeS001G026082E2AtanH6 := by
  have hBridge1 : q11EdgeS001G026082E2AtanDown = N3.frac (42708420347) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (42708420347 : Int) * (42708420347 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1824009168536043600409 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G026082E2AtanDown * q11EdgeS001G026082E2AtanDown) = N3.frac (1824009168536043600409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G026082E2AtanDown ^ 2) = (q11EdgeS001G026082E2AtanDown * q11EdgeS001G026082E2AtanDown) := pow_two q11EdgeS001G026082E2AtanDown
  have hBridge8 : (q11EdgeS001G026082E2AtanDown ^ 2) = N3.frac (1824009168536043600409) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G026082E2AtanDown ^ 2)) = N3.frac (-1824009168536043600409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1824009168536043600409) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G026082E2AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G026082E2AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G026082E2AtanH5_exact : hsum (-q11EdgeS001G026082E2AtanDown ^ 2) 5 1 = q11EdgeS001G026082E2AtanH5 := by
  have hBridge1 : q11EdgeS001G026082E2AtanDown = N3.frac (42708420347) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (42708420347 : Int) * (42708420347 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1824009168536043600409 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G026082E2AtanDown * q11EdgeS001G026082E2AtanDown) = N3.frac (1824009168536043600409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G026082E2AtanDown ^ 2) = (q11EdgeS001G026082E2AtanDown * q11EdgeS001G026082E2AtanDown) := pow_two q11EdgeS001G026082E2AtanDown
  have hBridge8 : (q11EdgeS001G026082E2AtanDown ^ 2) = N3.frac (1824009168536043600409) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G026082E2AtanDown ^ 2)) = N3.frac (-1824009168536043600409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1824009168536043600409) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G026082E2AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G026082E2AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-1824009168536043600409 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G026082E2AtanDown ^ 2)) * q11EdgeS001G026082E2AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G026082E2AtanDown ^ 2)) * q11EdgeS001G026082E2AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G026082E2AtanDown ^ 2)) * q11EdgeS001G026082E2AtanH6)) = q11EdgeS001G026082E2AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G026082E2AtanDown ^ 2) 5 0 q11EdgeS001G026082E2AtanH6 q11EdgeS001G026082E2AtanH5 q11EdgeS001G026082E2AtanH6_exact hBridge33
private theorem root158SharedFracBridge_3ba0984d88252702 : q11EdgeS001G026082E2AtanH4 = N3.frac (13281767933244096529364255) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G026082E2AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G026082E2AtanH4_exact : hsum (-q11EdgeS001G026082E2AtanDown ^ 2) 4 2 = q11EdgeS001G026082E2AtanH4 := by
  have hBridge1 : q11EdgeS001G026082E2AtanDown = N3.frac (42708420347) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (42708420347 : Int) * (42708420347 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1824009168536043600409 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G026082E2AtanDown * q11EdgeS001G026082E2AtanDown) = N3.frac (1824009168536043600409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G026082E2AtanDown ^ 2) = (q11EdgeS001G026082E2AtanDown * q11EdgeS001G026082E2AtanDown) := pow_two q11EdgeS001G026082E2AtanDown
  have hBridge8 : (q11EdgeS001G026082E2AtanDown ^ 2) = N3.frac (1824009168536043600409) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G026082E2AtanDown ^ 2)) = N3.frac (-1824009168536043600409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1824009168536043600409) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G026082E2AtanH4 = N3.frac (13281767933244096529364255) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_3ba0984d88252702
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G026082E2AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-1824009168536043600409 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-1824009168536043600409 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G026082E2AtanDown ^ 2)) * q11EdgeS001G026082E2AtanH5) = N3.frac (-1824009168536043600409) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-1824009168536043600409 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13281767933244096529364255 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G026082E2AtanDown ^ 2)) * q11EdgeS001G026082E2AtanH5)) = N3.frac (13281767933244096529364255) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13281767933244096529364255 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13281767933244096529364255 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G026082E2AtanDown ^ 2)) * q11EdgeS001G026082E2AtanH5)) = q11EdgeS001G026082E2AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G026082E2AtanDown ^ 2) 4 1 q11EdgeS001G026082E2AtanH5 q11EdgeS001G026082E2AtanH4 q11EdgeS001G026082E2AtanH5_exact hBridge33
private theorem root158SharedFracBridge_5f3090d4bf3e9a99 : q11EdgeS001G026082E2AtanH3 = N3.frac (144519079630367152146885605984722276770843125892559) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G026082E2AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G026082E2AtanH3_exact : hsum (-q11EdgeS001G026082E2AtanDown ^ 2) 3 3 = q11EdgeS001G026082E2AtanH3 := by
  have hBridge1 : q11EdgeS001G026082E2AtanDown = N3.frac (42708420347) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (42708420347 : Int) * (42708420347 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1824009168536043600409 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G026082E2AtanDown * q11EdgeS001G026082E2AtanDown) = N3.frac (1824009168536043600409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G026082E2AtanDown ^ 2) = (q11EdgeS001G026082E2AtanDown * q11EdgeS001G026082E2AtanDown) := pow_two q11EdgeS001G026082E2AtanDown
  have hBridge8 : (q11EdgeS001G026082E2AtanDown ^ 2) = N3.frac (1824009168536043600409) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G026082E2AtanDown ^ 2)) = N3.frac (-1824009168536043600409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1824009168536043600409) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G026082E2AtanH3 = N3.frac (144519079630367152146885605984722276770843125892559) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_5f3090d4bf3e9a99
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G026082E2AtanH4 = N3.frac (13281767933244096529364255) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_3ba0984d88252702
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-1824009168536043600409 : Int) * (13281767933244096529364255 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-24226066484605250754170350598534596442027980295 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G026082E2AtanDown ^ 2)) * q11EdgeS001G026082E2AtanH4) = N3.frac (-24226066484605250754170350598534596442027980295) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-24226066484605250754170350598534596442027980295 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144519079630367152146885605984722276770843125892559 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G026082E2AtanDown ^ 2)) * q11EdgeS001G026082E2AtanH4)) = N3.frac (144519079630367152146885605984722276770843125892559) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144519079630367152146885605984722276770843125892559 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144519079630367152146885605984722276770843125892559 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G026082E2AtanDown ^ 2)) * q11EdgeS001G026082E2AtanH4)) = q11EdgeS001G026082E2AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G026082E2AtanDown ^ 2) 3 2 q11EdgeS001G026082E2AtanH4 q11EdgeS001G026082E2AtanH3 q11EdgeS001G026082E2AtanH4_exact hBridge33
private theorem root158SharedFracBridge_098681a05cc74915 : q11EdgeS001G026082E2AtanH2 = N3.frac (1223106995260049439078751031969388763693385542615773956306178660605473221613) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G026082E2AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G026082E2AtanH2_exact : hsum (-q11EdgeS001G026082E2AtanDown ^ 2) 2 4 = q11EdgeS001G026082E2AtanH2 := by
  have hBridge1 : q11EdgeS001G026082E2AtanDown = N3.frac (42708420347) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (42708420347 : Int) * (42708420347 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1824009168536043600409 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G026082E2AtanDown * q11EdgeS001G026082E2AtanDown) = N3.frac (1824009168536043600409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G026082E2AtanDown ^ 2) = (q11EdgeS001G026082E2AtanDown * q11EdgeS001G026082E2AtanDown) := pow_two q11EdgeS001G026082E2AtanDown
  have hBridge8 : (q11EdgeS001G026082E2AtanDown ^ 2) = N3.frac (1824009168536043600409) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G026082E2AtanDown ^ 2)) = N3.frac (-1824009168536043600409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1824009168536043600409) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G026082E2AtanH2 = N3.frac (1223106995260049439078751031969388763693385542615773956306178660605473221613) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_098681a05cc74915
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G026082E2AtanH3 = N3.frac (144519079630367152146885605984722276770843125892559) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_5f3090d4bf3e9a99
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-1824009168536043600409 : Int) * (144519079630367152146885605984722276770843125892559 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-263604126274180264494827209090753555012159583805996334418887378062456631 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G026082E2AtanDown ^ 2)) * q11EdgeS001G026082E2AtanH3) = N3.frac (-263604126274180264494827209090753555012159583805996334418887378062456631) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-263604126274180264494827209090753555012159583805996334418887378062456631 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1223106995260049439078751031969388763693385542615773956306178660605473221613 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G026082E2AtanDown ^ 2)) * q11EdgeS001G026082E2AtanH3)) = N3.frac (1223106995260049439078751031969388763693385542615773956306178660605473221613) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1223106995260049439078751031969388763693385542615773956306178660605473221613 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1223106995260049439078751031969388763693385542615773956306178660605473221613 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G026082E2AtanDown ^ 2)) * q11EdgeS001G026082E2AtanH3)) = q11EdgeS001G026082E2AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G026082E2AtanDown ^ 2) 2 3 q11EdgeS001G026082E2AtanH3 q11EdgeS001G026082E2AtanH2 q11EdgeS001G026082E2AtanH3_exact hBridge33
private theorem root158SharedFracBridge_f499c0ad658a9385 : q11EdgeS001G026082E2AtanH1 = N3.frac (2464834068115196243767812540670967951558527007136478891204312648167418981429835864410932541537305563) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G026082E2AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G026082E2AtanH1_exact : hsum (-q11EdgeS001G026082E2AtanDown ^ 2) 1 5 = q11EdgeS001G026082E2AtanH1 := by
  have hBridge1 : q11EdgeS001G026082E2AtanDown = N3.frac (42708420347) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (42708420347 : Int) * (42708420347 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1824009168536043600409 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G026082E2AtanDown * q11EdgeS001G026082E2AtanDown) = N3.frac (1824009168536043600409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G026082E2AtanDown ^ 2) = (q11EdgeS001G026082E2AtanDown * q11EdgeS001G026082E2AtanDown) := pow_two q11EdgeS001G026082E2AtanDown
  have hBridge8 : (q11EdgeS001G026082E2AtanDown ^ 2) = N3.frac (1824009168536043600409) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G026082E2AtanDown ^ 2)) = N3.frac (-1824009168536043600409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1824009168536043600409) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G026082E2AtanH1 = N3.frac (2464834068115196243767812540670967951558527007136478891204312648167418981429835864410932541537305563) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_f499c0ad658a9385
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G026082E2AtanH2 = N3.frac (1223106995260049439078751031969388763693385542615773956306178660605473221613) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_098681a05cc74915
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-1824009168536043600409 : Int) * (1223106995260049439078751031969388763693385542615773956306178660605473221613 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-2230958373454901398437529954864740807596716185455058084520408867244801846803970865588668874439717 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G026082E2AtanDown ^ 2)) * q11EdgeS001G026082E2AtanH2) = N3.frac (-2230958373454901398437529954864740807596716185455058084520408867244801846803970865588668874439717) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-2230958373454901398437529954864740807596716185455058084520408867244801846803970865588668874439717 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2464834068115196243767812540670967951558527007136478891204312648167418981429835864410932541537305563 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G026082E2AtanDown ^ 2)) * q11EdgeS001G026082E2AtanH2)) = N3.frac (2464834068115196243767812540670967951558527007136478891204312648167418981429835864410932541537305563) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2464834068115196243767812540670967951558527007136478891204312648167418981429835864410932541537305563 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2464834068115196243767812540670967951558527007136478891204312648167418981429835864410932541537305563 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G026082E2AtanDown ^ 2)) * q11EdgeS001G026082E2AtanH2)) = q11EdgeS001G026082E2AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G026082E2AtanDown ^ 2) 1 4 q11EdgeS001G026082E2AtanH2 q11EdgeS001G026082E2AtanH1 q11EdgeS001G026082E2AtanH2_exact hBridge33
private theorem root158SharedFracBridge_20bf35e592a2a6df : q11EdgeS001G026082E2AtanH0 = N3.frac (8942999947631976150200725045909872035075226191598294448713649428199864291713377736479685946512911248737008211083790759772573) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G026082E2AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G026082E2AtanH0_exact : hsum (-q11EdgeS001G026082E2AtanDown ^ 2) 0 6 = q11EdgeS001G026082E2AtanH0 := by
  have hBridge1 : q11EdgeS001G026082E2AtanDown = N3.frac (42708420347) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (42708420347 : Int) * (42708420347 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1824009168536043600409 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G026082E2AtanDown * q11EdgeS001G026082E2AtanDown) = N3.frac (1824009168536043600409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G026082E2AtanDown ^ 2) = (q11EdgeS001G026082E2AtanDown * q11EdgeS001G026082E2AtanDown) := pow_two q11EdgeS001G026082E2AtanDown
  have hBridge8 : (q11EdgeS001G026082E2AtanDown ^ 2) = N3.frac (1824009168536043600409) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G026082E2AtanDown ^ 2)) = N3.frac (-1824009168536043600409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1824009168536043600409) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G026082E2AtanH0 = N3.frac (8942999947631976150200725045909872035075226191598294448713649428199864291713377736479685946512911248737008211083790759772573) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_20bf35e592a2a6df
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G026082E2AtanH1 = N3.frac (2464834068115196243767812540670967951558527007136478891204312648167418981429835864410932541537305563) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_f499c0ad658a9385
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-1824009168536043600409 : Int) * (2464834068115196243767812540670967951558527007136478891204312648167418981429835864410932541537305563 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-4495879939162112957034885080564109477204380554965023244585242213479718574977002912035202602766337188396279801779304775267 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G026082E2AtanDown ^ 2)) * q11EdgeS001G026082E2AtanH1) = N3.frac (-4495879939162112957034885080564109477204380554965023244585242213479718574977002912035202602766337188396279801779304775267) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-4495879939162112957034885080564109477204380554965023244585242213479718574977002912035202602766337188396279801779304775267 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8942999947631976150200725045909872035075226191598294448713649428199864291713377736479685946512911248737008211083790759772573 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G026082E2AtanDown ^ 2)) * q11EdgeS001G026082E2AtanH1)) = N3.frac (8942999947631976150200725045909872035075226191598294448713649428199864291713377736479685946512911248737008211083790759772573) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8942999947631976150200725045909872035075226191598294448713649428199864291713377736479685946512911248737008211083790759772573 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8942999947631976150200725045909872035075226191598294448713649428199864291713377736479685946512911248737008211083790759772573 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G026082E2AtanDown ^ 2)) * q11EdgeS001G026082E2AtanH1)) = q11EdgeS001G026082E2AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G026082E2AtanDown ^ 2) 0 5 q11EdgeS001G026082E2AtanH1 q11EdgeS001G026082E2AtanH0 q11EdgeS001G026082E2AtanH1_exact hBridge33
theorem q11EdgeS001G026082E2AtanP0_exact : (q11EdgeS001G026082E2AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G026082E2AtanP0 := by
  have hBridge1 : q11EdgeS001G026082E2AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G026082E2AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_b884442ea207d01a : q11EdgeS001G026082E2AtanP1 = N3.frac (1824009168536043600409) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G026082E2AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G026082E2AtanP1_exact : (q11EdgeS001G026082E2AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G026082E2AtanP1 := by
  have hBridge1 : q11EdgeS001G026082E2AtanP1 = N3.frac (1824009168536043600409) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_b884442ea207d01a
  have hBridge2 : q11EdgeS001G026082E2AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G026082E2AtanDown = N3.frac (42708420347) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (42708420347 : Int) * (42708420347 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1824009168536043600409 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G026082E2AtanDown * q11EdgeS001G026082E2AtanDown) = N3.frac (1824009168536043600409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G026082E2AtanDown ^ 2) = (q11EdgeS001G026082E2AtanDown * q11EdgeS001G026082E2AtanDown) := pow_two q11EdgeS001G026082E2AtanDown
  have hBridge10 : (q11EdgeS001G026082E2AtanDown ^ 2) = N3.frac (1824009168536043600409) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (1824009168536043600409 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1824009168536043600409 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G026082E2AtanP0 * (q11EdgeS001G026082E2AtanDown ^ 2)) = N3.frac (1824009168536043600409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1824009168536043600409 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (1824009168536043600409 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G026082E2AtanP0 * (q11EdgeS001G026082E2AtanDown ^ 2)) = q11EdgeS001G026082E2AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G026082E2AtanDown ^ 2) 0 q11EdgeS001G026082E2AtanP0 q11EdgeS001G026082E2AtanP1 q11EdgeS001G026082E2AtanP0_exact hBridge19
private theorem root158SharedFracBridge_f1e4be79622d82f5 : q11EdgeS001G026082E2AtanP2 = N3.frac (3327009446903549107474831840963443664967281) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G026082E2AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G026082E2AtanP2_exact : (q11EdgeS001G026082E2AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G026082E2AtanP2 := by
  have hBridge1 : q11EdgeS001G026082E2AtanP2 = N3.frac (3327009446903549107474831840963443664967281) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_f1e4be79622d82f5
  have hBridge2 : q11EdgeS001G026082E2AtanP1 = N3.frac (1824009168536043600409) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_b884442ea207d01a
  have hBridge3 : q11EdgeS001G026082E2AtanDown = N3.frac (42708420347) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (42708420347 : Int) * (42708420347 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1824009168536043600409 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G026082E2AtanDown * q11EdgeS001G026082E2AtanDown) = N3.frac (1824009168536043600409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G026082E2AtanDown ^ 2) = (q11EdgeS001G026082E2AtanDown * q11EdgeS001G026082E2AtanDown) := pow_two q11EdgeS001G026082E2AtanDown
  have hBridge10 : (q11EdgeS001G026082E2AtanDown ^ 2) = N3.frac (1824009168536043600409) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1824009168536043600409 : Int) * (1824009168536043600409 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (3327009446903549107474831840963443664967281 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G026082E2AtanP1 * (q11EdgeS001G026082E2AtanDown ^ 2)) = N3.frac (3327009446903549107474831840963443664967281) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3327009446903549107474831840963443664967281 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (3327009446903549107474831840963443664967281 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G026082E2AtanP1 * (q11EdgeS001G026082E2AtanDown ^ 2)) = q11EdgeS001G026082E2AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G026082E2AtanDown ^ 2) 1 q11EdgeS001G026082E2AtanP1 q11EdgeS001G026082E2AtanP2 q11EdgeS001G026082E2AtanP1_exact hBridge19
private theorem root158SharedFracBridge_30723543f10374df : q11EdgeS001G026082E2AtanP3 = N3.frac (6068495734958104906285244787306786552133718997552511648423217929) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G026082E2AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G026082E2AtanP3_exact : (q11EdgeS001G026082E2AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G026082E2AtanP3 := by
  have hBridge1 : q11EdgeS001G026082E2AtanP3 = N3.frac (6068495734958104906285244787306786552133718997552511648423217929) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_30723543f10374df
  have hBridge2 : q11EdgeS001G026082E2AtanP2 = N3.frac (3327009446903549107474831840963443664967281) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_f1e4be79622d82f5
  have hBridge3 : q11EdgeS001G026082E2AtanDown = N3.frac (42708420347) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (42708420347 : Int) * (42708420347 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1824009168536043600409 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G026082E2AtanDown * q11EdgeS001G026082E2AtanDown) = N3.frac (1824009168536043600409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G026082E2AtanDown ^ 2) = (q11EdgeS001G026082E2AtanDown * q11EdgeS001G026082E2AtanDown) := pow_two q11EdgeS001G026082E2AtanDown
  have hBridge10 : (q11EdgeS001G026082E2AtanDown ^ 2) = N3.frac (1824009168536043600409) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3327009446903549107474831840963443664967281 : Int) * (1824009168536043600409 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (6068495734958104906285244787306786552133718997552511648423217929 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G026082E2AtanP2 * (q11EdgeS001G026082E2AtanDown ^ 2)) = N3.frac (6068495734958104906285244787306786552133718997552511648423217929) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (6068495734958104906285244787306786552133718997552511648423217929 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (6068495734958104906285244787306786552133718997552511648423217929 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G026082E2AtanP2 * (q11EdgeS001G026082E2AtanDown ^ 2)) = q11EdgeS001G026082E2AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G026082E2AtanDown ^ 2) 2 q11EdgeS001G026082E2AtanP2 q11EdgeS001G026082E2AtanP3 q11EdgeS001G026082E2AtanP2_exact hBridge19
private theorem root158SharedFracBridge_38043d1873909347 : q11EdgeS001G026082E2AtanP4 = N3.frac (11068991859785459747803670473912458849050842699317372920809872849619666398450800532961) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G026082E2AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G026082E2AtanP4_exact : (q11EdgeS001G026082E2AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G026082E2AtanP4 := by
  have hBridge1 : q11EdgeS001G026082E2AtanP4 = N3.frac (11068991859785459747803670473912458849050842699317372920809872849619666398450800532961) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_38043d1873909347
  have hBridge2 : q11EdgeS001G026082E2AtanP3 = N3.frac (6068495734958104906285244787306786552133718997552511648423217929) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_30723543f10374df
  have hBridge3 : q11EdgeS001G026082E2AtanDown = N3.frac (42708420347) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (42708420347 : Int) * (42708420347 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1824009168536043600409 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G026082E2AtanDown * q11EdgeS001G026082E2AtanDown) = N3.frac (1824009168536043600409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G026082E2AtanDown ^ 2) = (q11EdgeS001G026082E2AtanDown * q11EdgeS001G026082E2AtanDown) := pow_two q11EdgeS001G026082E2AtanDown
  have hBridge10 : (q11EdgeS001G026082E2AtanDown ^ 2) = N3.frac (1824009168536043600409) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (6068495734958104906285244787306786552133718997552511648423217929 : Int) * (1824009168536043600409 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (11068991859785459747803670473912458849050842699317372920809872849619666398450800532961 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G026082E2AtanP3 * (q11EdgeS001G026082E2AtanDown ^ 2)) = N3.frac (11068991859785459747803670473912458849050842699317372920809872849619666398450800532961) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (11068991859785459747803670473912458849050842699317372920809872849619666398450800532961 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (11068991859785459747803670473912458849050842699317372920809872849619666398450800532961 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G026082E2AtanP3 * (q11EdgeS001G026082E2AtanDown ^ 2)) = q11EdgeS001G026082E2AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G026082E2AtanDown ^ 2) 3 q11EdgeS001G026082E2AtanP3 q11EdgeS001G026082E2AtanP4 q11EdgeS001G026082E2AtanP3_exact hBridge19
private theorem root158SharedFracBridge_712aa3711d13660c : q11EdgeS001G026082E2AtanP5 = N3.frac (20189942638699511342506173549987254420992906931808021522069742849654801506339423771579195283984710517581049) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G026082E2AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G026082E2AtanP5_exact : (q11EdgeS001G026082E2AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G026082E2AtanP5 := by
  have hBridge1 : q11EdgeS001G026082E2AtanP5 = N3.frac (20189942638699511342506173549987254420992906931808021522069742849654801506339423771579195283984710517581049) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_712aa3711d13660c
  have hBridge2 : q11EdgeS001G026082E2AtanP4 = N3.frac (11068991859785459747803670473912458849050842699317372920809872849619666398450800532961) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_38043d1873909347
  have hBridge3 : q11EdgeS001G026082E2AtanDown = N3.frac (42708420347) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (42708420347 : Int) * (42708420347 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1824009168536043600409 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G026082E2AtanDown * q11EdgeS001G026082E2AtanDown) = N3.frac (1824009168536043600409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G026082E2AtanDown ^ 2) = (q11EdgeS001G026082E2AtanDown * q11EdgeS001G026082E2AtanDown) := pow_two q11EdgeS001G026082E2AtanDown
  have hBridge10 : (q11EdgeS001G026082E2AtanDown ^ 2) = N3.frac (1824009168536043600409) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (11068991859785459747803670473912458849050842699317372920809872849619666398450800532961 : Int) * (1824009168536043600409 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (20189942638699511342506173549987254420992906931808021522069742849654801506339423771579195283984710517581049 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G026082E2AtanP4 * (q11EdgeS001G026082E2AtanDown ^ 2)) = N3.frac (20189942638699511342506173549987254420992906931808021522069742849654801506339423771579195283984710517581049) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (20189942638699511342506173549987254420992906931808021522069742849654801506339423771579195283984710517581049 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (20189942638699511342506173549987254420992906931808021522069742849654801506339423771579195283984710517581049 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G026082E2AtanP4 * (q11EdgeS001G026082E2AtanDown ^ 2)) = q11EdgeS001G026082E2AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G026082E2AtanDown ^ 2) 4 q11EdgeS001G026082E2AtanP4 q11EdgeS001G026082E2AtanP5 q11EdgeS001G026082E2AtanP4_exact hBridge19
private theorem root158SharedFracBridge_8b6cdbf3dfd636b4 : q11EdgeS001G026082E2AtanP6 = N3.frac (36826640485204709829950920569281800778084566702478322536573950593850028793513062461450011392586189403599936001008987399427049041) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS001G026082E2AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G026082E2AtanP6_exact : (q11EdgeS001G026082E2AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G026082E2AtanP6 := by
  have hBridge1 : q11EdgeS001G026082E2AtanP6 = N3.frac (36826640485204709829950920569281800778084566702478322536573950593850028793513062461450011392586189403599936001008987399427049041) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_8b6cdbf3dfd636b4
  have hBridge2 : q11EdgeS001G026082E2AtanP5 = N3.frac (20189942638699511342506173549987254420992906931808021522069742849654801506339423771579195283984710517581049) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_712aa3711d13660c
  have hBridge3 : q11EdgeS001G026082E2AtanDown = N3.frac (42708420347) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (42708420347 : Int) * (42708420347 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1824009168536043600409 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G026082E2AtanDown * q11EdgeS001G026082E2AtanDown) = N3.frac (1824009168536043600409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G026082E2AtanDown ^ 2) = (q11EdgeS001G026082E2AtanDown * q11EdgeS001G026082E2AtanDown) := pow_two q11EdgeS001G026082E2AtanDown
  have hBridge10 : (q11EdgeS001G026082E2AtanDown ^ 2) = N3.frac (1824009168536043600409) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (20189942638699511342506173549987254420992906931808021522069742849654801506339423771579195283984710517581049 : Int) * (1824009168536043600409 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (36826640485204709829950920569281800778084566702478322536573950593850028793513062461450011392586189403599936001008987399427049041 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G026082E2AtanP5 * (q11EdgeS001G026082E2AtanDown ^ 2)) = N3.frac (36826640485204709829950920569281800778084566702478322536573950593850028793513062461450011392586189403599936001008987399427049041) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (36826640485204709829950920569281800778084566702478322536573950593850028793513062461450011392586189403599936001008987399427049041 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (36826640485204709829950920569281800778084566702478322536573950593850028793513062461450011392586189403599936001008987399427049041 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G026082E2AtanP5 * (q11EdgeS001G026082E2AtanDown ^ 2)) = q11EdgeS001G026082E2AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G026082E2AtanDown ^ 2) 5 q11EdgeS001G026082E2AtanP5 q11EdgeS001G026082E2AtanP6 q11EdgeS001G026082E2AtanP5_exact hBridge19
def q11EdgeS001G026082E2AtanSeries : QI := ⟨((6002604675080372906169820234127710450883863216342581551674558765599659435887576918973880072247970993422528601306633575237556127508336872079056282975611027523773 : Rat) / (45045 * 2 ^ 520)), ((6002604675220992080518361061933392015708524558528822241856805458972741087977685682012038522950755511216417435047321007527929769987655372501858429802574742484803 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS001G026082E2AtanShifted : QI := ⟨((4184660437428923477734509047987291465603060452326590595876489079309296224933567831753933110382831143484140088107577552049333530177199442331236608130560781000466608210004847149 : Rat) / (4295825958251953125 * 2 ^ 520)), ((4184660437442333967261044619887302993564411948420422807147217038605335505277222690300874032490425818039131765654487137307753134938890321740367115292312618843557371025897379283 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS001G026082E2AtanPositive : QI := ⟨((18976712541018162962711924007978095463365020865511503750740565288067281648907478962307731915209461533447545060343365957102476080520841773666736656686302325299927548706248632877 : Rat) / (4295825958251953125 * 2 ^ 520)), ((18976712541031573452312184519844447846593744426552135563917092567845325855972271250692618010746580490664895188544685718740326530625795624775172259508608866908061903284772885971 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS001G026082E2AtanValue : QI := ⟨((1415064977017 : Rat) / 1099511627776), ((1415064977019 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_19de08ff31ae6830 : q11EdgeS001G026082E2AtanSeries.lo = N3.frac (6002604675080372906169820234127710450883863216342581551674558765599659435887576918973880072247970993422528601306633575237556127508336872079056282975611027523773) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G026082E2AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_8e86386d06ed2f57 : q11EdgeS001G026082E2AtanSeries.hi = N3.frac (6002604675220992080518361061933392015708524558528822241856805458972741087977685682012038522950755511216417435047321007527929769987655372501858429802574742484803) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G026082E2AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G026082E2AtanSeries_exact : atser q11EdgeS001G026082E2AtanRatio = q11EdgeS001G026082E2AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G026082E2AtanRatio q11EdgeS001G026082E2AtanDown q11EdgeS001G026082E2AtanUp q11EdgeS001G026082E2AtanH0 q11EdgeS001G026082E2AtanP6 q11EdgeS001G026082E2AtanSeries
    q11EdgeS001G026082E2AtanDown_exact q11EdgeS001G026082E2AtanUp_exact q11EdgeS001G026082E2AtanH0_exact q11EdgeS001G026082E2AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G026082E2AtanDown = N3.frac (42708420347) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G026082E2AtanUp = N3.frac (10677105087) (274877906944) := rfl
  have hBridge6 : q11EdgeS001G026082E2AtanH0 = N3.frac (8942999947631976150200725045909872035075226191598294448713649428199864291713377736479685946512911248737008211083790759772573) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_20bf35e592a2a6df
  have hBridge7 : q11EdgeS001G026082E2AtanP6 = N3.frac (36826640485204709829950920569281800778084566702478322536573950593850028793513062461450011392586189403599936001008987399427049041) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_8b6cdbf3dfd636b4
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (42708420347 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 42708420347 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS001G026082E2AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (42708420347 : Int) * (8942999947631976150200725045909872035075226191598294448713649428199864291713377736479685946512911248737008211083790759772573 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (381941400926665424681051373684889687950973087956883919083939173215955999698850365212765823430221972473764819534157040206561545805742831 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G026082E2AtanDown * q11EdgeS001G026082E2AtanH0) = N3.frac (381941400926665424681051373684889687950973087956883919083939173215955999698850365212765823430221972473764819534157040206561545805742831) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (42708420347 : Int) * (36826640485204709829950920569281800778084566702478322536573950593850028793513062461450011392586189403599936001008987399427049041 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (1572807641809970781761706806052495683527547340242803885547443563212557302791409138438873569682509816475903301753390049979556797404811237227 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS001G026082E2AtanDown * q11EdgeS001G026082E2AtanP6) = N3.frac (1572807641809970781761706806052495683527547340242803885547443563212557302791409138438873569682509816475903301753390049979556797404811237227) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1572807641809970781761706806052495683527547340242803885547443563212557302791409138438873569682509816475903301753390049979556797404811237227 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (1572807641809970781761706806052495683527547340242803885547443563212557302791409138438873569682509816475903301753390049979556797404811237227 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS001G026082E2AtanDown * q11EdgeS001G026082E2AtanP6) / (13 : Rat)) = N3.frac (1572807641809970781761706806052495683527547340242803885547443563212557302791409138438873569682509816475903301753390049979556797404811237227) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((381941400926665424681051373684889687950973087956883919083939173215955999698850365212765823430221972473764819534157040206561545805742831 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (1572807641809970781761706806052495683527547340242803885547443563212557302791409138438873569682509816475903301753390049979556797404811237227 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (6002604675080372906169820234127710450883863216342581551674558765599659435887576918973880072247970993422528601306633575237556127508336872079056282975611027523773 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS001G026082E2AtanDown * q11EdgeS001G026082E2AtanH0) - ((q11EdgeS001G026082E2AtanDown * q11EdgeS001G026082E2AtanP6) / (13 : Rat))) = N3.frac (6002604675080372906169820234127710450883863216342581551674558765599659435887576918973880072247970993422528601306633575237556127508336872079056282975611027523773) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((381941400926665424681051373684889687950973087956883919083939173215955999698850365212765823430221972473764819534157040206561545805742831 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (1572807641809970781761706806052495683527547340242803885547443563212557302791409138438873569682509816475903301753390049979556797404811237227 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (6002604675080372917069377191870807968492491382286376638520461833482290362731360812036902180592436322803922439206426603415566008659329918437384888990952901506883 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS001G026082E2AtanDown * q11EdgeS001G026082E2AtanH0) + ((q11EdgeS001G026082E2AtanDown * q11EdgeS001G026082E2AtanP6) / (13 : Rat))) = N3.frac (6002604675080372917069377191870807968492491382286376638520461833482290362731360812036902180592436322803922439206426603415566008659329918437384888990952901506883) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((10677105087 : Int) * 1099511627776 - (42708420347 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS001G026082E2AtanUp - q11EdgeS001G026082E2AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((6002604675080372917069377191870807968492491382286376638520461833482290362731360812036902180592436322803922439206426603415566008659329918437384888990952901506883 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (6002604675220992080518361061933392015708524558528822241856805458972741087977685682012038522950755511216417435047321007527929769987655372501858429802574742484803 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS001G026082E2AtanDown * q11EdgeS001G026082E2AtanH0) + ((q11EdgeS001G026082E2AtanDown * q11EdgeS001G026082E2AtanP6) / (13 : Rat))) + (q11EdgeS001G026082E2AtanUp - q11EdgeS001G026082E2AtanDown)) = N3.frac (6002604675220992080518361061933392015708524558528822241856805458972741087977685682012038522950755511216417435047321007527929769987655372501858429802574742484803) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS001G026082E2AtanSeries.lo = N3.frac (6002604675080372906169820234127710450883863216342581551674558765599659435887576918973880072247970993422528601306633575237556127508336872079056282975611027523773) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_19de08ff31ae6830
  have hBridge52 : q11EdgeS001G026082E2AtanSeries.hi = N3.frac (6002604675220992080518361061933392015708524558528822241856805458972741087977685682012038522950755511216417435047321007527929769987655372501858429802574742484803) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8e86386d06ed2f57
  have hInt53 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (6002604675080372906169820234127710450883863216342581551674558765599659435887576918973880072247970993422528601306633575237556127508336872079056282975611027523773 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (6002604675080372906169820234127710450883863216342581551674558765599659435887576918973880072247970993422528601306633575237556127508336872079056282975611027523773 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS001G026082E2AtanDown * q11EdgeS001G026082E2AtanH0) - ((q11EdgeS001G026082E2AtanDown * q11EdgeS001G026082E2AtanP6) / (13 : Rat))) = q11EdgeS001G026082E2AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (6002604675220992080518361061933392015708524558528822241856805458972741087977685682012038522950755511216417435047321007527929769987655372501858429802574742484803 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (6002604675220992080518361061933392015708524558528822241856805458972741087977685682012038522950755511216417435047321007527929769987655372501858429802574742484803 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS001G026082E2AtanDown * q11EdgeS001G026082E2AtanH0) + ((q11EdgeS001G026082E2AtanDown * q11EdgeS001G026082E2AtanP6) / (13 : Rat))) + (q11EdgeS001G026082E2AtanUp - q11EdgeS001G026082E2AtanDown)) = q11EdgeS001G026082E2AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_da979fcdc3b48969 : q11EdgeS001G026082E2AtanShifted.lo = N3.frac (4184660437428923477734509047987291465603060452326590595876489079309296224933567831753933110382831143484140088107577552049333530177199442331236608130560781000466608210004847149) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G026082E2AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_b58fc9692d634450 : q11EdgeS001G026082E2AtanShifted.hi = N3.frac (4184660437442333967261044619887302993564411948420422807147217038605335505277222690300874032490425818039131765654487137307753134938890321740367115292312618843557371025897379283) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G026082E2AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G026082E2AtanShifted_exact : atanS q11EdgeS001G026082E2AtanReduced = q11EdgeS001G026082E2AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G026082E2AtanReduced q11EdgeS001G026082E2AtanRatio q11EdgeS001G026082E2AtanIndex q11EdgeS001G026082E2AtanSeries q11EdgeS001G026082E2AtanShifted
    q11EdgeS001G026082E2AtanIndex_exact q11EdgeS001G026082E2AtanRatio_exact q11EdgeS001G026082E2AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS001G026082E2AtanSeries.lo = N3.frac (6002604675080372906169820234127710450883863216342581551674558765599659435887576918973880072247970993422528601306633575237556127508336872079056282975611027523773) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_19de08ff31ae6830
  have hBridge9 : q11EdgeS001G026082E2AtanSeries.hi = N3.frac (6002604675220992080518361061933392015708524558528822241856805458972741087977685682012038522950755511216417435047321007527929769987655372501858429802574742484803) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8e86386d06ed2f57
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((244978663126864154172 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (6002604675080372906169820234127710450883863216342581551674558765599659435887576918973880072247970993422528601306633575237556127508336872079056282975611027523773 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (4184660437428923477734509047987291465603060452326590595876489079309296224933567831753933110382831143484140088107577552049333530177199442331236608130560781000466608210004847149 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS001G026082E2AtanSeries.lo) = N3.frac (4184660437428923477734509047987291465603060452326590595876489079309296224933567831753933110382831143484140088107577552049333530177199442331236608130560781000466608210004847149) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((244978663126864154174 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (6002604675220992080518361061933392015708524558528822241856805458972741087977685682012038522950755511216417435047321007527929769987655372501858429802574742484803 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (4184660437442333967261044619887302993564411948420422807147217038605335505277222690300874032490425818039131765654487137307753134938890321740367115292312618843557371025897379283 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS001G026082E2AtanSeries.hi) = N3.frac (4184660437442333967261044619887302993564411948420422807147217038605335505277222690300874032490425818039131765654487137307753134938890321740367115292312618843557371025897379283) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS001G026082E2AtanShifted.lo = N3.frac (4184660437428923477734509047987291465603060452326590595876489079309296224933567831753933110382831143484140088107577552049333530177199442331236608130560781000466608210004847149) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_da979fcdc3b48969
  have hBridge21 : q11EdgeS001G026082E2AtanShifted.hi = N3.frac (4184660437442333967261044619887302993564411948420422807147217038605335505277222690300874032490425818039131765654487137307753134938890321740367115292312618843557371025897379283) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b58fc9692d634450
  have hInt22 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (4184660437428923477734509047987291465603060452326590595876489079309296224933567831753933110382831143484140088107577552049333530177199442331236608130560781000466608210004847149 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (4184660437428923477734509047987291465603060452326590595876489079309296224933567831753933110382831143484140088107577552049333530177199442331236608130560781000466608210004847149 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS001G026082E2AtanSeries.lo) = q11EdgeS001G026082E2AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt27 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt28 : (4184660437442333967261044619887302993564411948420422807147217038605335505277222690300874032490425818039131765654487137307753134938890321740367115292312618843557371025897379283 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (4184660437442333967261044619887302993564411948420422807147217038605335505277222690300874032490425818039131765654487137307753134938890321740367115292312618843557371025897379283 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS001G026082E2AtanSeries.hi) = q11EdgeS001G026082E2AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS001G026082E2AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_71e1a94df0ae9d4e : q11EdgeS001G026082E2AtanPositive.lo = N3.frac (18976712541018162962711924007978095463365020865511503750740565288067281648907478962307731915209461533447545060343365957102476080520841773666736656686302325299927548706248632877) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G026082E2AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_a7b335ccd2471eda : q11EdgeS001G026082E2AtanPositive.hi = N3.frac (18976712541031573452312184519844447846593744426552135563917092567845325855972271250692618010746580490664895188544685718740326530625795624775172259508608866908061903284772885971) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G026082E2AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G026082E2AtanPositive_exact : atanP q11EdgeS001G026082E2AtanMagnitude = q11EdgeS001G026082E2AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G026082E2AtanMagnitude q11EdgeS001G026082E2AtanReduced q11EdgeS001G026082E2AtanShifted q11EdgeS001G026082E2AtanPositive
    q11EdgeS001G026082E2AtanReduced_exact q11EdgeS001G026082E2AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G026082E2AtanMagnitude = N3.frac (2003982739309830288481) (584512618650000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (584512618650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 584512618649999999999 rfl
  have hInt7 : (1 : Int) * 584512618650000000000 < (2003982739309830288481 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1419470120659830288480 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G026082E2AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS001G026082E2AtanShifted.lo = N3.frac (4184660437428923477734509047987291465603060452326590595876489079309296224933567831753933110382831143484140088107577552049333530177199442331236608130560781000466608210004847149) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_da979fcdc3b48969
  have hBridge24 : q11EdgeS001G026082E2AtanShifted.hi = N3.frac (4184660437442333967261044619887302993564411948420422807147217038605335505277222690300874032490425818039131765654487137307753134938890321740367115292312618843557371025897379283) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b58fc9692d634450
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt32 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt33 : ((157079632679489661923 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) - (4184660437442333967261044619887302993564411948420422807147217038605335505277222690300874032490425818039131765654487137307753134938890321740367115292312618843557371025897379283 : Int) * 100000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (18976712541018162962711924007978095463365020865511503750740565288067281648907478962307731915209461533447545060343365957102476080520841773666736656686302325299927548706248632877 : Int) * 100000000000000000000 * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G026082E2AtanShifted.hi) = N3.frac (18976712541018162962711924007978095463365020865511503750740565288067281648907478962307731915209461533447545060343365957102476080520841773666736656686302325299927548706248632877) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) - (4184660437428923477734509047987291465603060452326590595876489079309296224933567831753933110382831143484140088107577552049333530177199442331236608130560781000466608210004847149 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (18976712541031573452312184519844447846593744426552135563917092567845325855972271250692618010746580490664895188544685718740326530625795624775172259508608866908061903284772885971 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G026082E2AtanShifted.lo) = N3.frac (18976712541031573452312184519844447846593744426552135563917092567845325855972271250692618010746580490664895188544685718740326530625795624775172259508608866908061903284772885971) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G026082E2AtanPositive.lo = N3.frac (18976712541018162962711924007978095463365020865511503750740565288067281648907478962307731915209461533447545060343365957102476080520841773666736656686302325299927548706248632877) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_71e1a94df0ae9d4e
  have hBridge46 : q11EdgeS001G026082E2AtanPositive.hi = N3.frac (18976712541031573452312184519844447846593744426552135563917092567845325855972271250692618010746580490664895188544685718740326530625795624775172259508608866908061903284772885971) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a7b335ccd2471eda
  have hInt47 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt48 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt49 : (18976712541018162962711924007978095463365020865511503750740565288067281648907478962307731915209461533447545060343365957102476080520841773666736656686302325299927548706248632877 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (18976712541018162962711924007978095463365020865511503750740565288067281648907478962307731915209461533447545060343365957102476080520841773666736656686302325299927548706248632877 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G026082E2AtanShifted.hi) = q11EdgeS001G026082E2AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (18976712541031573452312184519844447846593744426552135563917092567845325855972271250692618010746580490664895188544685718740326530625795624775172259508608866908061903284772885971 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (18976712541031573452312184519844447846593744426552135563917092567845325855972271250692618010746580490664895188544685718740326530625795624775172259508608866908061903284772885971 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G026082E2AtanShifted.lo) = q11EdgeS001G026082E2AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G026082E2AtanValue_exact : atanI q11EdgeS001G026082E2AtanArgument = q11EdgeS001G026082E2AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G026082E2AtanArgument q11EdgeS001G026082E2AtanMagnitude q11EdgeS001G026082E2AtanPositive q11EdgeS001G026082E2AtanValue
    q11EdgeS001G026082E2AtanMagnitude_exact q11EdgeS001G026082E2AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G026082E2AtanArgument = N3.frac (2003982739309830288481) (584512618650000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (584512618650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 584512618649999999999 rfl
  have hInt7 : (0 : Int) * 584512618650000000000 ≤ (2003982739309830288481 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2003982739309830288481 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G026082E2AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G026082E2AtanPositive.lo = N3.frac (18976712541018162962711924007978095463365020865511503750740565288067281648907478962307731915209461533447545060343365957102476080520841773666736656686302325299927548706248632877) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_71e1a94df0ae9d4e
  have hBridge10 : q11EdgeS001G026082E2AtanPositive.hi = N3.frac (18976712541031573452312184519844447846593744426552135563917092567845325855972271250692618010746580490664895188544685718740326530625795624775172259508608866908061903284772885971) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a7b335ccd2471eda
  have hInt11 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt12 : (1415064977017 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) ≤ (18976712541018162962711924007978095463365020865511503750740565288067281648907478962307731915209461533447545060343365957102476080520841773666736656686302325299927548706248632877 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 2148105010227462590647753769862098922254069284867041011191820086543902896715158262848093027322250968182744283750338578809521107521884420766995953465771228872957197164899991552 rfl
  have hInt13 : (18976712541018162962711924007978095463365020865511503750740565288067281648907478962307731915209461533447545060343365957102476080520841773666736656686302325299927548706248632877 : Int) * 1099511627776 < ((1415064977017 : Int)+1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 12596882983040708462826659219497821458905794811533944333035665881045131789189698269623597103559784307703424784902255761051498024589056332241722399060572963127042802835100008447 rfl
  have hBridge14 : (rdn q11EdgeS001G026082E2AtanPositive.lo) = N3.frac (1415064977017) 1099511627776 := root129_rdn_cert (1415064977017 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((1415064977019 : Int)-1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) < (18976712541031573452312184519844447846593744426552135563917092567845325855972271250692618010746580490664895188544685718740326530625795624775172259508608866908061903284772885971 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 2148106266614846493001413427932983659602586569679890290591088214451836312208430630743116575836558580251949365007012447500580849006915211784362847352303962013317128443444330495 rfl
  have hInt17 : (18976712541031573452312184519844447846593744426552135563917092567845325855972271250692618010746580490664895188544685718740326530625795624775172259508608866908061903284772885971 : Int) * 1099511627776 ≤ (1415064977019 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 12596881726653324560472999561426936721557277526721095053636397753137198373696425901728573555045476695634219703645581892360438283104025541224355505174040229986682871556555669504 rfl
  have hBridge18 : (rup q11EdgeS001G026082E2AtanPositive.hi) = N3.frac (1415064977019) 1099511627776 := root129_rup_cert (1415064977019 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G026082E2AtanValue.lo = N3.frac (1415064977017) (1099511627776) := rfl
  have hBridge20 : q11EdgeS001G026082E2AtanValue.hi = N3.frac (1415064977019) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1415064977017 : Int) * 1099511627776 = (1415064977017 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G026082E2AtanPositive.lo) = q11EdgeS001G026082E2AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1415064977019 : Int) * 1099511627776 = (1415064977019 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G026082E2AtanPositive.hi) = q11EdgeS001G026082E2AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G026082E2 : EV := ⟨⟨((-659608017107 : Rat) / 1099511627776), ((-659608016903 : Rat) / 1099511627776)⟩, ⟨((-963259712335 : Rat) / 1099511627776), ((-240814927957 : Rat) / 274877906944)⟩, ⟨((1415064977017 : Rat) / 1099511627776), ((1415064977019 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS001G026082E2AtU_exact : edge q11EdgeS001G026082E2U q11EdgeS001G026082Y = q11EdgeS001G026082E2 := by
  refine q11Edge082_exact q11EdgeS001G026082E2U q11EdgeS001G026082Y q11EdgeS001G026082E2LogArgument q11EdgeS001G026082E2AtanArgument q11EdgeS001G026082E2LogValue q11EdgeS001G026082E2AtanValue q11EdgeS001G026082E2
    q11EdgeS001G026082E2LogArgument_exact q11EdgeS001G026082E2AtanArgument_exact q11EdgeS001G026082E2LogValue_exact q11EdgeS001G026082E2AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G026082E2U = N3.frac (2003982739309830288481) (5013030071942223845000) := rfl
  have hBridge5 : q11EdgeS001G026082Y = N3.frac (116902523730000000) (1002606014388444769) := rfl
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
  have hInt17 : 0 < (5013030071942223845000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5013030071942223844999 rfl
  have hInt18 : (0 : Int) * 5013030071942223845000 ≤ (2003982739309830288481 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2003982739309830288481 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G026082E2U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1002606014388444769 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1002606014388444768 rfl
  have hInt22 : (0 : Int) * 1002606014388444769 ≤ (116902523730000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 116902523730000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G026082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G026082E2LogValue.lo = N3.frac (-963259712335) (549755813888) := rfl
  have hBridge25 : q11EdgeS001G026082E2LogValue.hi = N3.frac (-240814927957) (137438953472) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (-963259712335 : Int) * (1099511627776 : Int) = (-963259712335 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G026082E2LogValue.lo) = N3.frac (-963259712335) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (-240814927957 : Int) * (274877906944 : Int) = (-240814927957 : Int) * 2 * 137438953472 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G026082E2LogValue.hi) = N3.frac (-240814927957) (274877906944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G026082E2AtanValue.lo = N3.frac (1415064977017) (1099511627776) := rfl
  have hBridge37 : q11EdgeS001G026082E2AtanValue.hi = N3.frac (1415064977019) (1099511627776) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((-963259712335 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-2062771340111 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G026082E2LogValue.lo) - (1 : Rat)) = N3.frac (-2062771340111) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5013030071942223845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5511884854491232925641311518720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (2003982739309830288481 : Int) * (-2062771340111 : Int) * (5511884854491232925641311518720000 : Int) = (-4133758160725451383405930096561391 : Int) * 5013030071942223845000 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS001G026082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G026082E2LogValue.lo) - (1 : Rat))) = N3.frac (-4133758160725451383405930096561391) (5511884854491232925641311518720000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1002606014388444769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (8612320085142551446314549248 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (116902523730000000 : Int) * (1415064977017 : Int) * (8612320085142551446314549248 : Int) = (1292380211368919899323515625 : Int) * 1002606014388444769 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS001G026082Y * q11EdgeS001G026082E2AtanValue.lo) = N3.frac (1292380211368919899323515625) (8612320085142551446314549248) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (5511884854491232925641311518720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (8612320085142551446314549248 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (5511884854491232925641311518720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-4133758160725451383405930096561391 : Int) * 8612320085142551446314549248 + (1292380211368919899323515625 : Int) * 5511884854491232925641311518720000) * (5511884854491232925641311518720000 : Int) = (-3306634825449342647838880096561391 : Int) * 5511884854491232925641311518720000 * 8612320085142551446314549248 := rfl
  have hBridge57 : ((q11EdgeS001G026082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G026082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS001G026082Y * q11EdgeS001G026082E2AtanValue.lo)) = N3.frac (-3306634825449342647838880096561391) (5511884854491232925641311518720000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((-240814927957 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-515692834901 : Int) * 274877906944 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G026082E2LogValue.hi) - (1 : Rat)) = N3.frac (-515692834901) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5013030071942223845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (1377971213622808231410327879680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (2003982739309830288481 : Int) * (-515692834901 : Int) * (1377971213622808231410327879680000 : Int) = (-1033439539927358033643961535075381 : Int) * 5013030071942223845000 * 274877906944 := rfl
  have hBridge67 : (q11EdgeS001G026082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G026082E2LogValue.hi) - (1 : Rat))) = N3.frac (-1033439539927358033643961535075381) (1377971213622808231410327879680000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1002606014388444769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (8612320085142551446314549248 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (116902523730000000 : Int) * (1415064977019 : Int) * (8612320085142551446314549248 : Int) = (1292380211370746501256796875 : Int) * 1002606014388444769 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS001G026082Y * q11EdgeS001G026082E2AtanValue.hi) = N3.frac (1292380211370746501256796875) (8612320085142551446314549248) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (1377971213622808231410327879680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (8612320085142551446314549248 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1377971213622808231410327879680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-1033439539927358033643961535075381 : Int) * 8612320085142551446314549248 + (1292380211370746501256796875 : Int) * 1377971213622808231410327879680000) * (1377971213622808231410327879680000 : Int) = (-826658706108038593442874035075381 : Int) * 1377971213622808231410327879680000 * 8612320085142551446314549248 := rfl
  have hBridge77 : ((q11EdgeS001G026082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G026082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS001G026082Y * q11EdgeS001G026082E2AtanValue.hi)) = N3.frac (-826658706108038593442874035075381) (1377971213622808231410327879680000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (5511884854491232925641311518720000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-659608017107 : Int) * 5511884854491232925641311518720000 ≤ (-3306634825449342647838880096561391 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2451008043430883634674832018243584 rfl
  have hInt80 : (-3306634825449342647838880096561391 : Int) * 1099511627776 < ((-659608017107 : Int)+1) * 5511884854491232925641311518720000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3060876811060349290966479500476415 rfl
  have hBridge81 : (rdn ((q11EdgeS001G026082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G026082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS001G026082Y * q11EdgeS001G026082E2AtanValue.lo))) = N3.frac (-659608017107) 1099511627776 := root129_rdn_cert (-659608017107 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (1377971213622808231410327879680000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-659608016903 : Int)-1) * 1377971213622808231410327879680000 < (-826658706108038593442874035075381 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 487179389049985446690435937337343 rfl
  have hInt84 : (-826658706108038593442874035075381 : Int) * 1099511627776 ≤ (-659608016903 : Int) * 1377971213622808231410327879680000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 890791824572822784719891942342656 rfl
  have hBridge85 : (rup ((q11EdgeS001G026082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G026082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS001G026082Y * q11EdgeS001G026082E2AtanValue.hi))) = N3.frac (-659608016903) 1099511627776 := root129_rup_cert (-659608016903 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G026082E2.g.lo = N3.frac (-659608017107) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-659608017107 : Int) * 1099511627776 = (-659608017107 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G026082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G026082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS001G026082Y * q11EdgeS001G026082E2AtanValue.lo))) = q11EdgeS001G026082E2.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G026082E2.g.hi = N3.frac (-659608016903) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-659608016903 : Int) * 1099511627776 = (-659608016903 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G026082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G026082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS001G026082Y * q11EdgeS001G026082E2AtanValue.hi))) = q11EdgeS001G026082E2.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G026082E2.l.lo = N3.frac (-963259712335) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (-963259712335 : Int) * 1099511627776 = (-963259712335 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G026082E2LogValue.lo) = q11EdgeS001G026082E2.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G026082E2.l.hi = N3.frac (-240814927957) (274877906944) := rfl
  have hInt102 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (-240814927957 : Int) * 274877906944 = (-240814927957 : Int) * 274877906944 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G026082E2LogValue.hi) = q11EdgeS001G026082E2.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G026082E2.a.lo = N3.frac (1415064977017) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1415064977017 : Int) * 1099511627776 = (1415064977017 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS001G026082E2AtanValue.lo = q11EdgeS001G026082E2.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G026082E2.a.hi = N3.frac (1415064977019) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1415064977019 : Int) * 1099511627776 = (1415064977019 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS001G026082E2AtanValue.hi = q11EdgeS001G026082E2.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G026082E2_exact : edge (q11EdgeS001G026082X - 2) q11EdgeS001G026082Y = q11EdgeS001G026082E2 := by
  rw [q11EdgeS001G026082E2U_exact]
  exact q11EdgeS001G026082E2AtU_exact

end Li2Lean.P0.Q11Data
end
