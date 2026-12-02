/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S004G012.Coordinates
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
def q11EdgeS004G012082E0U : Rat := ((11948340987438316809121 : Rat) / 5556984104937970645000)
def q11EdgeS004G012082E0LogArgument : Rat := ((157367254075624510857837621110012015148792641 : Rat) / 30880072342533258745447043090881716025000000)
def q11EdgeS004G012082E0AtanArgument : Rat := ((11948340987438316809121 : Rat) / 3821570583350000000000)
theorem q11EdgeS004G012082E0U_exact : q11EdgeS004G012082X = q11EdgeS004G012082E0U := by
  have hBridge1 : q11EdgeS004G012082X = N3.frac (11948340987438316809121) (5556984104937970645000) := rfl
  have hBridge2 : q11EdgeS004G012082E0U = N3.frac (11948340987438316809121) (5556984104937970645000) := rfl
  have hInt3 : (5556984104937970645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5556984104937970645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (11948340987438316809121 : Int) * 5556984104937970645000 = (11948340987438316809121 : Int) * 5556984104937970645000 := rfl
  have hBridge6 : q11EdgeS004G012082X = q11EdgeS004G012082E0U := by simpa only [hBridge1, hBridge2] using N3.eq hInt3 hInt4 hInt5
  exact hBridge6
theorem q11EdgeS004G012082E0LogArgument_exact : q11EdgeS004G012082E0U ^ 2 + q11EdgeS004G012082Y ^ 2 = q11EdgeS004G012082E0LogArgument := by
  have hBridge1 : q11EdgeS004G012082E0U = N3.frac (11948340987438316809121) (5556984104937970645000) := rfl
  have hInt2 : (5556984104937970645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5556984104937970645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (30880072342533258745447043090881716025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (11948340987438316809121 : Int) * (11948340987438316809121 : Int) * (30880072342533258745447043090881716025000000 : Int) = (142762852352098451560615121110012015148792641 : Int) * 5556984104937970645000 * 5556984104937970645000 := rfl
  have hBridge6 : (q11EdgeS004G012082E0U * q11EdgeS004G012082E0U) = N3.frac (142762852352098451560615121110012015148792641) (30880072342533258745447043090881716025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G012082E0U ^ 2) = (q11EdgeS004G012082E0U * q11EdgeS004G012082E0U) := pow_two q11EdgeS004G012082E0U
  have hBridge8 : (q11EdgeS004G012082E0U ^ 2) = N3.frac (142762852352098451560615121110012015148792641) (30880072342533258745447043090881716025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G012082Y = N3.frac (764314116670000000) (1111396820987594129) := rfl
  have hInt10 : (1111396820987594129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1111396820987594129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1235202893701330349817881723635268641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (764314116670000000 : Int) * (764314116670000000 : Int) * (1235202893701330349817881723635268641 : Int) = (584176068941042371888900000000000000 : Int) * 1111396820987594129 * 1111396820987594129 := rfl
  have hBridge14 : (q11EdgeS004G012082Y * q11EdgeS004G012082Y) = N3.frac (584176068941042371888900000000000000) (1235202893701330349817881723635268641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS004G012082Y ^ 2) = (q11EdgeS004G012082Y * q11EdgeS004G012082Y) := pow_two q11EdgeS004G012082Y
  have hBridge16 : (q11EdgeS004G012082Y ^ 2) = N3.frac (584176068941042371888900000000000000) (1235202893701330349817881723635268641) := hBridge15.trans hBridge14
  have hInt17 : (30880072342533258745447043090881716025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1235202893701330349817881723635268641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (30880072342533258745447043090881716025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((142762852352098451560615121110012015148792641 : Int) * 1235202893701330349817881723635268641 + (584176068941042371888900000000000000 : Int) * 30880072342533258745447043090881716025000000) * (30880072342533258745447043090881716025000000 : Int) = (157367254075624510857837621110012015148792641 : Int) * 30880072342533258745447043090881716025000000 * 1235202893701330349817881723635268641 := rfl
  have hBridge21 : ((q11EdgeS004G012082E0U ^ 2) + (q11EdgeS004G012082Y ^ 2)) = N3.frac (157367254075624510857837621110012015148792641) (30880072342533258745447043090881716025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G012082E0LogArgument = N3.frac (157367254075624510857837621110012015148792641) (30880072342533258745447043090881716025000000) := rfl
  have hInt23 : (30880072342533258745447043090881716025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (30880072342533258745447043090881716025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (157367254075624510857837621110012015148792641 : Int) * 30880072342533258745447043090881716025000000 = (157367254075624510857837621110012015148792641 : Int) * 30880072342533258745447043090881716025000000 := rfl
  have hBridge26 : ((q11EdgeS004G012082E0U ^ 2) + (q11EdgeS004G012082Y ^ 2)) = q11EdgeS004G012082E0LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G012082E0AtanArgument_exact : q11EdgeS004G012082E0U / q11EdgeS004G012082Y = q11EdgeS004G012082E0AtanArgument := by
  have hBridge1 : q11EdgeS004G012082E0U = N3.frac (11948340987438316809121) (5556984104937970645000) := rfl
  have hBridge2 : q11EdgeS004G012082Y = N3.frac (764314116670000000) (1111396820987594129) := rfl
  have hInt3 : (5556984104937970645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1111396820987594129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (3821570583350000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (764314116670000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (11948340987438316809121 : Int) * 1111396820987594129 * (3821570583350000000000 : Int) = (11948340987438316809121 : Int) * 5556984104937970645000 * (764314116670000000 : Int) := rfl
  have hBridge8 : (q11EdgeS004G012082E0U / q11EdgeS004G012082Y) = N3.frac (11948340987438316809121) (3821570583350000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G012082E0AtanArgument = N3.frac (11948340987438316809121) (3821570583350000000000) := rfl
  have hInt10 : (3821570583350000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (3821570583350000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (11948340987438316809121 : Int) * 3821570583350000000000 = (11948340987438316809121 : Int) * 3821570583350000000000 := rfl
  have hBridge13 : (q11EdgeS004G012082E0U / q11EdgeS004G012082Y) = q11EdgeS004G012082E0AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G012082E0LogK : Int := 2
def q11EdgeS004G012082E0LogDown : Rat := ((1400799225533 : Rat) / 1099511627776)
def q11EdgeS004G012082E0LogUp : Rat := ((700399612767 : Rat) / 549755813888)
def q11EdgeS004G012082E0LogY : Rat := ((301287597757 : Rat) / 2500310853309)
theorem q11EdgeS004G012082E0LogK_exact : logRed q11EdgeS004G012082E0LogArgument = q11EdgeS004G012082E0LogK := by
  have hBridge1 : q11EdgeS004G012082E0LogArgument = N3.frac (157367254075624510857837621110012015148792641) (30880072342533258745447043090881716025000000) := rfl
  have hInt2 : (30880072342533258745447043090881716025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-3612159334409163599463486293803830879607039 : Int) * 157367254075624510857837621110012015148792641 + (18407845339036331276277043928275607799110775 : Int) * 30880072342533258745447043090881716025000000 = 1 := rfl
  have hBridge4 : q11EdgeS004G012082E0LogArgument.num = (157367254075624510857837621110012015148792641 : Int) ∧ q11EdgeS004G012082E0LogArgument.den = (30880072342533258745447043090881716025000000 : Nat) := N3.canonical hInt2 (-3612159334409163599463486293803830879607039) (18407845339036331276277043928275607799110775) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 146 ≤ 157367254075624510857837621110012015148792641 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (157367254075624510857837621110012015148792641 : Nat) < 2 ^ (146 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 157367254075624510857837621110012015148792641 = 146 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 30880072342533258745447043090881716025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (30880072342533258745447043090881716025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 30880072342533258745447043090881716025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (30880072342533258745447043090881716025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (123520289370133034981788172363526864100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (157367254075624510857837621110012015148792641 : Int) * 1 * (123520289370133034981788172363526864100000000 : Int) = (157367254075624510857837621110012015148792641 : Int) * 30880072342533258745447043090881716025000000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS004G012082E0LogArgument / pow2z (2 : Int)) = N3.frac (157367254075624510857837621110012015148792641) (123520289370133034981788172363526864100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (123520289370133034981788172363526864100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 123520289370133034981788172363526864099999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (157367254075624510857837621110012015148792641 : Int) * 3 ≤ (4 : Int) * 123520289370133034981788172363526864100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 21979395253658607353639826124071410953622077 rfl
  have hBridge42 : (q11EdgeS004G012082E0LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (123520289370133034981788172363526864100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 123520289370133034981788172363526864099999999 rfl
  have hInt45 : (2 : Int) * 123520289370133034981788172363526864100000000 ≤ (157367254075624510857837621110012015148792641 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 225061183486607462609936518602982317246377923 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS004G012082E0LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (146 : Int) - 144 = 2 := rfl
  have he : (Nat.log2 q11EdgeS004G012082E0LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G012082E0LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 157367254075624510857837621110012015148792641 : Int) - (Nat.log2 30880072342533258745447043090881716025000000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS004G012082E0LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS004G012082E0LogDown_exact : rdn (q11EdgeS004G012082E0LogArgument / pow2z q11EdgeS004G012082E0LogK) = q11EdgeS004G012082E0LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G012082E0LogK = pow2z (2 : Int) := by simp only [q11EdgeS004G012082E0LogK]
  have hBridge8 : pow2z q11EdgeS004G012082E0LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G012082E0LogArgument = N3.frac (157367254075624510857837621110012015148792641) (30880072342533258745447043090881716025000000) := rfl
  have hInt10 : (30880072342533258745447043090881716025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (123520289370133034981788172363526864100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (157367254075624510857837621110012015148792641 : Int) * 1 * (123520289370133034981788172363526864100000000 : Int) = (157367254075624510857837621110012015148792641 : Int) * 30880072342533258745447043090881716025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS004G012082E0LogArgument / pow2z q11EdgeS004G012082E0LogK) = N3.frac (157367254075624510857837621110012015148792641) (123520289370133034981788172363526864100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (123520289370133034981788172363526864100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1400799225533 : Int) * 123520289370133034981788172363526864100000000 ≤ (157367254075624510857837621110012015148792641 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 34868353397160307872905379446826481699996416 rfl
  have hInt18 : (157367254075624510857837621110012015148792641 : Int) * 1099511627776 < ((1400799225533 : Int)+1) * 123520289370133034981788172363526864100000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 88651935972972727108882792916700382400003583 rfl
  have hBridge19 : (rdn (q11EdgeS004G012082E0LogArgument / pow2z q11EdgeS004G012082E0LogK)) = N3.frac (1400799225533) 1099511627776 := root129_rdn_cert (1400799225533 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G012082E0LogDown = N3.frac (1400799225533) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1400799225533 : Int) * 1099511627776 = (1400799225533 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS004G012082E0LogArgument / pow2z q11EdgeS004G012082E0LogK)) = q11EdgeS004G012082E0LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G012082E0LogUp_exact : rup (q11EdgeS004G012082E0LogArgument / pow2z q11EdgeS004G012082E0LogK) = q11EdgeS004G012082E0LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G012082E0LogK = pow2z (2 : Int) := by simp only [q11EdgeS004G012082E0LogK]
  have hBridge8 : pow2z q11EdgeS004G012082E0LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G012082E0LogArgument = N3.frac (157367254075624510857837621110012015148792641) (30880072342533258745447043090881716025000000) := rfl
  have hInt10 : (30880072342533258745447043090881716025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (123520289370133034981788172363526864100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (157367254075624510857837621110012015148792641 : Int) * 1 * (123520289370133034981788172363526864100000000 : Int) = (157367254075624510857837621110012015148792641 : Int) * 30880072342533258745447043090881716025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS004G012082E0LogArgument / pow2z q11EdgeS004G012082E0LogK) = N3.frac (157367254075624510857837621110012015148792641) (123520289370133034981788172363526864100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (123520289370133034981788172363526864100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1400799225534 : Int)-1) * 123520289370133034981788172363526864100000000 < (157367254075624510857837621110012015148792641 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 34868353397160307872905379446826481699996415 rfl
  have hInt18 : (157367254075624510857837621110012015148792641 : Int) * 1099511627776 ≤ (1400799225534 : Int) * 123520289370133034981788172363526864100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 88651935972972727108882792916700382400003584 rfl
  have hBridge19 : (rup (q11EdgeS004G012082E0LogArgument / pow2z q11EdgeS004G012082E0LogK)) = N3.frac (1400799225534) 1099511627776 := root129_rup_cert (1400799225534 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G012082E0LogUp = N3.frac (700399612767) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1400799225534 : Int) * 549755813888 = (700399612767 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS004G012082E0LogArgument / pow2z q11EdgeS004G012082E0LogK)) = q11EdgeS004G012082E0LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G012082E0LogY_exact : logCoordinate q11EdgeS004G012082E0LogDown = q11EdgeS004G012082E0LogY := by
  have hBridge1 : q11EdgeS004G012082E0LogDown = N3.frac (1400799225533) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1400799225533 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (301287597757 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS004G012082E0LogDown - (1 : Rat)) = N3.frac (301287597757) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1400799225533 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2500310853309 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS004G012082E0LogDown + (1 : Rat)) = N3.frac (2500310853309) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2500310853309 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2500310853309 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (301287597757 : Int) * 1099511627776 * (2500310853309 : Int) = (301287597757 : Int) * 1099511627776 * (2500310853309 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G012082E0LogDown - (1 : Rat)) / (q11EdgeS004G012082E0LogDown + (1 : Rat))) = N3.frac (301287597757) (2500310853309) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G012082E0LogDown = ((q11EdgeS004G012082E0LogDown - (1 : Rat)) / (q11EdgeS004G012082E0LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G012082E0LogDown = N3.frac (301287597757) (2500310853309) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G012082E0LogY = N3.frac (301287597757) (2500310853309) := rfl
  have hInt23 : (2500310853309 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2500310853309 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (301287597757 : Int) * 2500310853309 = (301287597757 : Int) * 2500310853309 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G012082E0LogDown = q11EdgeS004G012082E0LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G012082E0LogH0 : Rat := ((1231387963020858962319221418576242417382017231983694594329793567252660186827408857583738323096974802685335032121922909328802724 : Rat) / 1225404682294350098218338011825423205949691654308743342726750463096449481946122206111031888112029018490733893864261255618829795)
def q11EdgeS004G012082E0LogH1 : Rat := ((65913878996797362171448744067248914667797863602291854449633668372491931854255387763370302266216384121 : Rat) / 196016000358675994336112990722761299155687913941606070565133136800514731235854584958311059810944701195)
def q11EdgeS004G012082E0LogH2 : Rat := ((6336735610138681032556838248840481055238858839771778294383959072065312954144 : Rat) / 31354762187356478707139872496747168317649047117289251352103662548838815460595)
def q11EdgeS004G012082E0LogH3 : Rat := ((144938012485783970268754500839162068457640856464845 : Rat) / 1003102920197060389486195771054275347379737174413599)
def q11EdgeS004G012082E0LogH4 : Rat := ((2577187627554897457837916 : Rat) / 22922365998307525626248097)
def q11EdgeS004G012082E0LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G012082E0LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G012082E0LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G012082E0LogP1 : Rat := ((90774216562183831431049 : Rat) / 6251554363174779716249481)
def q11EdgeS004G012082E0LogP2 : Rat := ((8239958392478249408109922387662117523241240401 : Rat) / 39081931955729625564397237833283455092717032769361)
def q11EdgeS004G012082E0LogP3 : Rat := ((747975767582204766989491908104952357197015674335660778101769664610649 : Rat) / 244322822239141392523167837636990921955706860654201958587820747133808951641)
def q11EdgeS004G012082E0LogP4 : Rat := ((67896914309772736111877498169727776189906619115761230156624675074020628896573490377074640801 : Rat) / 1527397405392280475346334992644893240174191537207320030377660806237777126513152610064761505020348321)
def q11EdgeS004G012082E0LogP5 : Rat := ((6163289203459348687744222727439038469103973617559113776302701200052716915939438967449000550656949608002735473630249 : Rat) / 9548607913981948817285750741496804202205389514094103969299354257894411547632121086579469258015810533694030341799438355471401)
def q11EdgeS004G012082E0LogP6 : Rat := ((559467748890188403619005372515479078359160355575729505409787255719012547169777323092894881579395539787313374235228085484807983476764201201 : Rat) / 59693641466899083813728738560134701439184704273057874423962144434416760712460117105646200069477893314043940548878553603888390991703827193263476592881)
theorem q11EdgeS004G012082E0LogH6_exact : hsum (q11EdgeS004G012082E0LogY ^ 2) 6 0 = q11EdgeS004G012082E0LogH6 := by
  have hBridge1 : q11EdgeS004G012082E0LogY = N3.frac (301287597757) (2500310853309) := rfl
  have hInt2 : (2500310853309 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2500310853309 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6251554363174779716249481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (301287597757 : Int) * (301287597757 : Int) * (6251554363174779716249481 : Int) = (90774216562183831431049 : Int) * 2500310853309 * 2500310853309 := rfl
  have hBridge6 : (q11EdgeS004G012082E0LogY * q11EdgeS004G012082E0LogY) = N3.frac (90774216562183831431049) (6251554363174779716249481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G012082E0LogY ^ 2) = (q11EdgeS004G012082E0LogY * q11EdgeS004G012082E0LogY) := pow_two q11EdgeS004G012082E0LogY
  have hBridge8 : (q11EdgeS004G012082E0LogY ^ 2) = N3.frac (90774216562183831431049) (6251554363174779716249481) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G012082E0LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G012082E0LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G012082E0LogH5_exact : hsum (q11EdgeS004G012082E0LogY ^ 2) 5 1 = q11EdgeS004G012082E0LogH5 := by
  have hBridge1 : q11EdgeS004G012082E0LogY = N3.frac (301287597757) (2500310853309) := rfl
  have hInt2 : (2500310853309 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2500310853309 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6251554363174779716249481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (301287597757 : Int) * (301287597757 : Int) * (6251554363174779716249481 : Int) = (90774216562183831431049 : Int) * 2500310853309 * 2500310853309 := rfl
  have hBridge6 : (q11EdgeS004G012082E0LogY * q11EdgeS004G012082E0LogY) = N3.frac (90774216562183831431049) (6251554363174779716249481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G012082E0LogY ^ 2) = (q11EdgeS004G012082E0LogY * q11EdgeS004G012082E0LogY) := pow_two q11EdgeS004G012082E0LogY
  have hBridge8 : (q11EdgeS004G012082E0LogY ^ 2) = N3.frac (90774216562183831431049) (6251554363174779716249481) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G012082E0LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G012082E0LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (6251554363174779716249481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (90774216562183831431049 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 6251554363174779716249481 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G012082E0LogY ^ 2) * q11EdgeS004G012082E0LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G012082E0LogY ^ 2) * q11EdgeS004G012082E0LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G012082E0LogY ^ 2) * q11EdgeS004G012082E0LogH6)) = q11EdgeS004G012082E0LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G012082E0LogY ^ 2) 5 0 q11EdgeS004G012082E0LogH6 q11EdgeS004G012082E0LogH5 q11EdgeS004G012082E0LogH6_exact hBridge32
theorem q11EdgeS004G012082E0LogH4_exact : hsum (q11EdgeS004G012082E0LogY ^ 2) 4 2 = q11EdgeS004G012082E0LogH4 := by
  have hBridge1 : q11EdgeS004G012082E0LogY = N3.frac (301287597757) (2500310853309) := rfl
  have hInt2 : (2500310853309 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2500310853309 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6251554363174779716249481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (301287597757 : Int) * (301287597757 : Int) * (6251554363174779716249481 : Int) = (90774216562183831431049 : Int) * 2500310853309 * 2500310853309 := rfl
  have hBridge6 : (q11EdgeS004G012082E0LogY * q11EdgeS004G012082E0LogY) = N3.frac (90774216562183831431049) (6251554363174779716249481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G012082E0LogY ^ 2) = (q11EdgeS004G012082E0LogY * q11EdgeS004G012082E0LogY) := pow_two q11EdgeS004G012082E0LogY
  have hBridge8 : (q11EdgeS004G012082E0LogY ^ 2) = N3.frac (90774216562183831431049) (6251554363174779716249481) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G012082E0LogH4 = N3.frac (2577187627554897457837916) (22922365998307525626248097) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G012082E0LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (6251554363174779716249481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (68767097994922576878744291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (90774216562183831431049 : Int) * (1 : Int) * (68767097994922576878744291 : Int) = (90774216562183831431049 : Int) * 6251554363174779716249481 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G012082E0LogY ^ 2) * q11EdgeS004G012082E0LogH5) = N3.frac (90774216562183831431049) (68767097994922576878744291) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (68767097994922576878744291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (22922365998307525626248097 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 68767097994922576878744291 + (90774216562183831431049 : Int) * 9) * (22922365998307525626248097 : Int) = (2577187627554897457837916 : Int) * 9 * 68767097994922576878744291 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G012082E0LogY ^ 2) * q11EdgeS004G012082E0LogH5)) = N3.frac (2577187627554897457837916) (22922365998307525626248097) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (22922365998307525626248097 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (22922365998307525626248097 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2577187627554897457837916 : Int) * 22922365998307525626248097 = (2577187627554897457837916 : Int) * 22922365998307525626248097 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G012082E0LogY ^ 2) * q11EdgeS004G012082E0LogH5)) = q11EdgeS004G012082E0LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G012082E0LogY ^ 2) 4 1 q11EdgeS004G012082E0LogH5 q11EdgeS004G012082E0LogH4 q11EdgeS004G012082E0LogH5_exact hBridge32
theorem q11EdgeS004G012082E0LogH3_exact : hsum (q11EdgeS004G012082E0LogY ^ 2) 3 3 = q11EdgeS004G012082E0LogH3 := by
  have hBridge1 : q11EdgeS004G012082E0LogY = N3.frac (301287597757) (2500310853309) := rfl
  have hInt2 : (2500310853309 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2500310853309 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6251554363174779716249481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (301287597757 : Int) * (301287597757 : Int) * (6251554363174779716249481 : Int) = (90774216562183831431049 : Int) * 2500310853309 * 2500310853309 := rfl
  have hBridge6 : (q11EdgeS004G012082E0LogY * q11EdgeS004G012082E0LogY) = N3.frac (90774216562183831431049) (6251554363174779716249481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G012082E0LogY ^ 2) = (q11EdgeS004G012082E0LogY * q11EdgeS004G012082E0LogY) := pow_two q11EdgeS004G012082E0LogY
  have hBridge8 : (q11EdgeS004G012082E0LogY ^ 2) = N3.frac (90774216562183831431049) (6251554363174779716249481) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G012082E0LogH3 = N3.frac (144938012485783970268754500839162068457640856464845) (1003102920197060389486195771054275347379737174413599) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G012082E0LogH4 = N3.frac (2577187627554897457837916) (22922365998307525626248097) := rfl
  have hInt19 : (6251554363174779716249481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (22922365998307525626248097 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (143300417171008627069456538722039335339962453487657 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (90774216562183831431049 : Int) * (2577187627554897457837916 : Int) * (143300417171008627069456538722039335339962453487657 : Int) = (233942187825049028471137445303247588239771853884 : Int) * 6251554363174779716249481 * 22922365998307525626248097 := rfl
  have hBridge23 : ((q11EdgeS004G012082E0LogY ^ 2) * q11EdgeS004G012082E0LogH4) = N3.frac (233942187825049028471137445303247588239771853884) (143300417171008627069456538722039335339962453487657) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (143300417171008627069456538722039335339962453487657 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1003102920197060389486195771054275347379737174413599 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 143300417171008627069456538722039335339962453487657 + (233942187825049028471137445303247588239771853884 : Int) * 7) * (1003102920197060389486195771054275347379737174413599 : Int) = (144938012485783970268754500839162068457640856464845 : Int) * 7 * 143300417171008627069456538722039335339962453487657 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G012082E0LogY ^ 2) * q11EdgeS004G012082E0LogH4)) = N3.frac (144938012485783970268754500839162068457640856464845) (1003102920197060389486195771054275347379737174413599) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1003102920197060389486195771054275347379737174413599 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1003102920197060389486195771054275347379737174413599 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (144938012485783970268754500839162068457640856464845 : Int) * 1003102920197060389486195771054275347379737174413599 = (144938012485783970268754500839162068457640856464845 : Int) * 1003102920197060389486195771054275347379737174413599 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G012082E0LogY ^ 2) * q11EdgeS004G012082E0LogH4)) = q11EdgeS004G012082E0LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G012082E0LogY ^ 2) 3 2 q11EdgeS004G012082E0LogH4 q11EdgeS004G012082E0LogH3 q11EdgeS004G012082E0LogH4_exact hBridge32
theorem q11EdgeS004G012082E0LogH2_exact : hsum (q11EdgeS004G012082E0LogY ^ 2) 2 4 = q11EdgeS004G012082E0LogH2 := by
  have hBridge1 : q11EdgeS004G012082E0LogY = N3.frac (301287597757) (2500310853309) := rfl
  have hInt2 : (2500310853309 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2500310853309 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6251554363174779716249481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (301287597757 : Int) * (301287597757 : Int) * (6251554363174779716249481 : Int) = (90774216562183831431049 : Int) * 2500310853309 * 2500310853309 := rfl
  have hBridge6 : (q11EdgeS004G012082E0LogY * q11EdgeS004G012082E0LogY) = N3.frac (90774216562183831431049) (6251554363174779716249481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G012082E0LogY ^ 2) = (q11EdgeS004G012082E0LogY * q11EdgeS004G012082E0LogY) := pow_two q11EdgeS004G012082E0LogY
  have hBridge8 : (q11EdgeS004G012082E0LogY ^ 2) = N3.frac (90774216562183831431049) (6251554363174779716249481) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G012082E0LogH2 = N3.frac (6336735610138681032556838248840481055238858839771778294383959072065312954144) (31354762187356478707139872496747168317649047117289251352103662548838815460595) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G012082E0LogH3 = N3.frac (144938012485783970268754500839162068457640856464845) (1003102920197060389486195771054275347379737174413599) := rfl
  have hInt19 : (6251554363174779716249481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1003102920197060389486195771054275347379737174413599 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (6270952437471295741427974499349433663529809423457850270420732509767763092119 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (90774216562183831431049 : Int) * (144938012485783970268754500839162068457640856464845 : Int) * (6270952437471295741427974499349433663529809423457850270420732509767763092119 : Int) = (13156634533477058225772749898209478341809883262785604792645312459509972405 : Int) * 6251554363174779716249481 * 1003102920197060389486195771054275347379737174413599 := rfl
  have hBridge23 : ((q11EdgeS004G012082E0LogY ^ 2) * q11EdgeS004G012082E0LogH3) = N3.frac (13156634533477058225772749898209478341809883262785604792645312459509972405) (6270952437471295741427974499349433663529809423457850270420732509767763092119) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (6270952437471295741427974499349433663529809423457850270420732509767763092119 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (31354762187356478707139872496747168317649047117289251352103662548838815460595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 6270952437471295741427974499349433663529809423457850270420732509767763092119 + (13156634533477058225772749898209478341809883262785604792645312459509972405 : Int) * 5) * (31354762187356478707139872496747168317649047117289251352103662548838815460595 : Int) = (6336735610138681032556838248840481055238858839771778294383959072065312954144 : Int) * 5 * 6270952437471295741427974499349433663529809423457850270420732509767763092119 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G012082E0LogY ^ 2) * q11EdgeS004G012082E0LogH3)) = N3.frac (6336735610138681032556838248840481055238858839771778294383959072065312954144) (31354762187356478707139872496747168317649047117289251352103662548838815460595) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (31354762187356478707139872496747168317649047117289251352103662548838815460595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (31354762187356478707139872496747168317649047117289251352103662548838815460595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (6336735610138681032556838248840481055238858839771778294383959072065312954144 : Int) * 31354762187356478707139872496747168317649047117289251352103662548838815460595 = (6336735610138681032556838248840481055238858839771778294383959072065312954144 : Int) * 31354762187356478707139872496747168317649047117289251352103662548838815460595 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G012082E0LogY ^ 2) * q11EdgeS004G012082E0LogH3)) = q11EdgeS004G012082E0LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G012082E0LogY ^ 2) 2 3 q11EdgeS004G012082E0LogH3 q11EdgeS004G012082E0LogH2 q11EdgeS004G012082E0LogH3_exact hBridge32
theorem q11EdgeS004G012082E0LogH1_exact : hsum (q11EdgeS004G012082E0LogY ^ 2) 1 5 = q11EdgeS004G012082E0LogH1 := by
  have hBridge1 : q11EdgeS004G012082E0LogY = N3.frac (301287597757) (2500310853309) := rfl
  have hInt2 : (2500310853309 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2500310853309 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6251554363174779716249481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (301287597757 : Int) * (301287597757 : Int) * (6251554363174779716249481 : Int) = (90774216562183831431049 : Int) * 2500310853309 * 2500310853309 := rfl
  have hBridge6 : (q11EdgeS004G012082E0LogY * q11EdgeS004G012082E0LogY) = N3.frac (90774216562183831431049) (6251554363174779716249481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G012082E0LogY ^ 2) = (q11EdgeS004G012082E0LogY * q11EdgeS004G012082E0LogY) := pow_two q11EdgeS004G012082E0LogY
  have hBridge8 : (q11EdgeS004G012082E0LogY ^ 2) = N3.frac (90774216562183831431049) (6251554363174779716249481) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G012082E0LogH1 = N3.frac (65913878996797362171448744067248914667797863602291854449633668372491931854255387763370302266216384121) (196016000358675994336112990722761299155687913941606070565133136800514731235854584958311059810944701195) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G012082E0LogH2 = N3.frac (6336735610138681032556838248840481055238858839771778294383959072065312954144) (31354762187356478707139872496747168317649047117289251352103662548838815460595) := rfl
  have hInt19 : (6251554363174779716249481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (31354762187356478707139872496747168317649047117289251352103662548838815460595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (196016000358675994336112990722761299155687913941606070565133136800514731235854584958311059810944701195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (90774216562183831431049 : Int) * (6336735610138681032556838248840481055238858839771778294383959072065312954144 : Int) * (196016000358675994336112990722761299155687913941606070565133136800514731235854584958311059810944701195 : Int) = (575212210572030726077747159661814949235225621756497594589289438987021442303859443933282329234817056 : Int) * 6251554363174779716249481 * 31354762187356478707139872496747168317649047117289251352103662548838815460595 := rfl
  have hBridge23 : ((q11EdgeS004G012082E0LogY ^ 2) * q11EdgeS004G012082E0LogH2) = N3.frac (575212210572030726077747159661814949235225621756497594589289438987021442303859443933282329234817056) (196016000358675994336112990722761299155687913941606070565133136800514731235854584958311059810944701195) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (196016000358675994336112990722761299155687913941606070565133136800514731235854584958311059810944701195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (196016000358675994336112990722761299155687913941606070565133136800514731235854584958311059810944701195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 196016000358675994336112990722761299155687913941606070565133136800514731235854584958311059810944701195 + (575212210572030726077747159661814949235225621756497594589289438987021442303859443933282329234817056 : Int) * 3) * (196016000358675994336112990722761299155687913941606070565133136800514731235854584958311059810944701195 : Int) = (65913878996797362171448744067248914667797863602291854449633668372491931854255387763370302266216384121 : Int) * 3 * 196016000358675994336112990722761299155687913941606070565133136800514731235854584958311059810944701195 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G012082E0LogY ^ 2) * q11EdgeS004G012082E0LogH2)) = N3.frac (65913878996797362171448744067248914667797863602291854449633668372491931854255387763370302266216384121) (196016000358675994336112990722761299155687913941606070565133136800514731235854584958311059810944701195) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (196016000358675994336112990722761299155687913941606070565133136800514731235854584958311059810944701195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (196016000358675994336112990722761299155687913941606070565133136800514731235854584958311059810944701195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (65913878996797362171448744067248914667797863602291854449633668372491931854255387763370302266216384121 : Int) * 196016000358675994336112990722761299155687913941606070565133136800514731235854584958311059810944701195 = (65913878996797362171448744067248914667797863602291854449633668372491931854255387763370302266216384121 : Int) * 196016000358675994336112990722761299155687913941606070565133136800514731235854584958311059810944701195 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G012082E0LogY ^ 2) * q11EdgeS004G012082E0LogH2)) = q11EdgeS004G012082E0LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G012082E0LogY ^ 2) 1 4 q11EdgeS004G012082E0LogH2 q11EdgeS004G012082E0LogH1 q11EdgeS004G012082E0LogH2_exact hBridge32
theorem q11EdgeS004G012082E0LogH0_exact : hsum (q11EdgeS004G012082E0LogY ^ 2) 0 6 = q11EdgeS004G012082E0LogH0 := by
  have hBridge1 : q11EdgeS004G012082E0LogY = N3.frac (301287597757) (2500310853309) := rfl
  have hInt2 : (2500310853309 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2500310853309 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6251554363174779716249481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (301287597757 : Int) * (301287597757 : Int) * (6251554363174779716249481 : Int) = (90774216562183831431049 : Int) * 2500310853309 * 2500310853309 := rfl
  have hBridge6 : (q11EdgeS004G012082E0LogY * q11EdgeS004G012082E0LogY) = N3.frac (90774216562183831431049) (6251554363174779716249481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G012082E0LogY ^ 2) = (q11EdgeS004G012082E0LogY * q11EdgeS004G012082E0LogY) := pow_two q11EdgeS004G012082E0LogY
  have hBridge8 : (q11EdgeS004G012082E0LogY ^ 2) = N3.frac (90774216562183831431049) (6251554363174779716249481) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G012082E0LogH0 = N3.frac (1231387963020858962319221418576242417382017231983694594329793567252660186827408857583738323096974802685335032121922909328802724) (1225404682294350098218338011825423205949691654308743342726750463096449481946122206111031888112029018490733893864261255618829795) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G012082E0LogH1 = N3.frac (65913878996797362171448744067248914667797863602291854449633668372491931854255387763370302266216384121) (196016000358675994336112990722761299155687913941606070565133136800514731235854584958311059810944701195) := rfl
  have hInt19 : (6251554363174779716249481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (196016000358675994336112990722761299155687913941606070565133136800514731235854584958311059810944701195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1225404682294350098218338011825423205949691654308743342726750463096449481946122206111031888112029018490733893864261255618829795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (90774216562183831431049 : Int) * (65913878996797362171448744067248914667797863602291854449633668372491931854255387763370302266216384121 : Int) * (1225404682294350098218338011825423205949691654308743342726750463096449481946122206111031888112029018490733893864261255618829795 : Int) = (5983280726508864100883406750819211432325577674951251603043104156210704881286651472706434984945784194601138257661653709972929 : Int) * 6251554363174779716249481 * 196016000358675994336112990722761299155687913941606070565133136800514731235854584958311059810944701195 := rfl
  have hBridge23 : ((q11EdgeS004G012082E0LogY ^ 2) * q11EdgeS004G012082E0LogH1) = N3.frac (5983280726508864100883406750819211432325577674951251603043104156210704881286651472706434984945784194601138257661653709972929) (1225404682294350098218338011825423205949691654308743342726750463096449481946122206111031888112029018490733893864261255618829795) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1225404682294350098218338011825423205949691654308743342726750463096449481946122206111031888112029018490733893864261255618829795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1225404682294350098218338011825423205949691654308743342726750463096449481946122206111031888112029018490733893864261255618829795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1225404682294350098218338011825423205949691654308743342726750463096449481946122206111031888112029018490733893864261255618829795 + (5983280726508864100883406750819211432325577674951251603043104156210704881286651472706434984945784194601138257661653709972929 : Int) * 1) * (1225404682294350098218338011825423205949691654308743342726750463096449481946122206111031888112029018490733893864261255618829795 : Int) = (1231387963020858962319221418576242417382017231983694594329793567252660186827408857583738323096974802685335032121922909328802724 : Int) * 1 * 1225404682294350098218338011825423205949691654308743342726750463096449481946122206111031888112029018490733893864261255618829795 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G012082E0LogY ^ 2) * q11EdgeS004G012082E0LogH1)) = N3.frac (1231387963020858962319221418576242417382017231983694594329793567252660186827408857583738323096974802685335032121922909328802724) (1225404682294350098218338011825423205949691654308743342726750463096449481946122206111031888112029018490733893864261255618829795) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1225404682294350098218338011825423205949691654308743342726750463096449481946122206111031888112029018490733893864261255618829795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1225404682294350098218338011825423205949691654308743342726750463096449481946122206111031888112029018490733893864261255618829795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1231387963020858962319221418576242417382017231983694594329793567252660186827408857583738323096974802685335032121922909328802724 : Int) * 1225404682294350098218338011825423205949691654308743342726750463096449481946122206111031888112029018490733893864261255618829795 = (1231387963020858962319221418576242417382017231983694594329793567252660186827408857583738323096974802685335032121922909328802724 : Int) * 1225404682294350098218338011825423205949691654308743342726750463096449481946122206111031888112029018490733893864261255618829795 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G012082E0LogY ^ 2) * q11EdgeS004G012082E0LogH1)) = q11EdgeS004G012082E0LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G012082E0LogY ^ 2) 0 5 q11EdgeS004G012082E0LogH1 q11EdgeS004G012082E0LogH0 q11EdgeS004G012082E0LogH1_exact hBridge32
theorem q11EdgeS004G012082E0LogP0_exact : (q11EdgeS004G012082E0LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G012082E0LogP0 := by
  have hBridge1 : q11EdgeS004G012082E0LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G012082E0LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G012082E0LogP1_exact : (q11EdgeS004G012082E0LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G012082E0LogP1 := by
  have hBridge1 : q11EdgeS004G012082E0LogP1 = N3.frac (90774216562183831431049) (6251554363174779716249481) := rfl
  have hBridge2 : q11EdgeS004G012082E0LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G012082E0LogY = N3.frac (301287597757) (2500310853309) := rfl
  have hInt4 : (2500310853309 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2500310853309 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6251554363174779716249481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (301287597757 : Int) * (301287597757 : Int) * (6251554363174779716249481 : Int) = (90774216562183831431049 : Int) * 2500310853309 * 2500310853309 := rfl
  have hBridge8 : (q11EdgeS004G012082E0LogY * q11EdgeS004G012082E0LogY) = N3.frac (90774216562183831431049) (6251554363174779716249481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G012082E0LogY ^ 2) = (q11EdgeS004G012082E0LogY * q11EdgeS004G012082E0LogY) := pow_two q11EdgeS004G012082E0LogY
  have hBridge10 : (q11EdgeS004G012082E0LogY ^ 2) = N3.frac (90774216562183831431049) (6251554363174779716249481) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6251554363174779716249481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (6251554363174779716249481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (90774216562183831431049 : Int) * (6251554363174779716249481 : Int) = (90774216562183831431049 : Int) * 1 * 6251554363174779716249481 := rfl
  have hBridge15 : (q11EdgeS004G012082E0LogP0 * (q11EdgeS004G012082E0LogY ^ 2)) = N3.frac (90774216562183831431049) (6251554363174779716249481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (6251554363174779716249481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (6251554363174779716249481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (90774216562183831431049 : Int) * 6251554363174779716249481 = (90774216562183831431049 : Int) * 6251554363174779716249481 := rfl
  have hBridge19 : (q11EdgeS004G012082E0LogP0 * (q11EdgeS004G012082E0LogY ^ 2)) = q11EdgeS004G012082E0LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G012082E0LogY ^ 2) 0 q11EdgeS004G012082E0LogP0 q11EdgeS004G012082E0LogP1 q11EdgeS004G012082E0LogP0_exact hBridge19
theorem q11EdgeS004G012082E0LogP2_exact : (q11EdgeS004G012082E0LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G012082E0LogP2 := by
  have hBridge1 : q11EdgeS004G012082E0LogP2 = N3.frac (8239958392478249408109922387662117523241240401) (39081931955729625564397237833283455092717032769361) := rfl
  have hBridge2 : q11EdgeS004G012082E0LogP1 = N3.frac (90774216562183831431049) (6251554363174779716249481) := rfl
  have hBridge3 : q11EdgeS004G012082E0LogY = N3.frac (301287597757) (2500310853309) := rfl
  have hInt4 : (2500310853309 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2500310853309 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6251554363174779716249481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (301287597757 : Int) * (301287597757 : Int) * (6251554363174779716249481 : Int) = (90774216562183831431049 : Int) * 2500310853309 * 2500310853309 := rfl
  have hBridge8 : (q11EdgeS004G012082E0LogY * q11EdgeS004G012082E0LogY) = N3.frac (90774216562183831431049) (6251554363174779716249481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G012082E0LogY ^ 2) = (q11EdgeS004G012082E0LogY * q11EdgeS004G012082E0LogY) := pow_two q11EdgeS004G012082E0LogY
  have hBridge10 : (q11EdgeS004G012082E0LogY ^ 2) = N3.frac (90774216562183831431049) (6251554363174779716249481) := hBridge9.trans hBridge8
  have hInt11 : (6251554363174779716249481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6251554363174779716249481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (39081931955729625564397237833283455092717032769361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (90774216562183831431049 : Int) * (90774216562183831431049 : Int) * (39081931955729625564397237833283455092717032769361 : Int) = (8239958392478249408109922387662117523241240401 : Int) * 6251554363174779716249481 * 6251554363174779716249481 := rfl
  have hBridge15 : (q11EdgeS004G012082E0LogP1 * (q11EdgeS004G012082E0LogY ^ 2)) = N3.frac (8239958392478249408109922387662117523241240401) (39081931955729625564397237833283455092717032769361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (39081931955729625564397237833283455092717032769361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (39081931955729625564397237833283455092717032769361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8239958392478249408109922387662117523241240401 : Int) * 39081931955729625564397237833283455092717032769361 = (8239958392478249408109922387662117523241240401 : Int) * 39081931955729625564397237833283455092717032769361 := rfl
  have hBridge19 : (q11EdgeS004G012082E0LogP1 * (q11EdgeS004G012082E0LogY ^ 2)) = q11EdgeS004G012082E0LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G012082E0LogY ^ 2) 1 q11EdgeS004G012082E0LogP1 q11EdgeS004G012082E0LogP2 q11EdgeS004G012082E0LogP1_exact hBridge19
theorem q11EdgeS004G012082E0LogP3_exact : (q11EdgeS004G012082E0LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G012082E0LogP3 := by
  have hBridge1 : q11EdgeS004G012082E0LogP3 = N3.frac (747975767582204766989491908104952357197015674335660778101769664610649) (244322822239141392523167837636990921955706860654201958587820747133808951641) := rfl
  have hBridge2 : q11EdgeS004G012082E0LogP2 = N3.frac (8239958392478249408109922387662117523241240401) (39081931955729625564397237833283455092717032769361) := rfl
  have hBridge3 : q11EdgeS004G012082E0LogY = N3.frac (301287597757) (2500310853309) := rfl
  have hInt4 : (2500310853309 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2500310853309 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6251554363174779716249481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (301287597757 : Int) * (301287597757 : Int) * (6251554363174779716249481 : Int) = (90774216562183831431049 : Int) * 2500310853309 * 2500310853309 := rfl
  have hBridge8 : (q11EdgeS004G012082E0LogY * q11EdgeS004G012082E0LogY) = N3.frac (90774216562183831431049) (6251554363174779716249481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G012082E0LogY ^ 2) = (q11EdgeS004G012082E0LogY * q11EdgeS004G012082E0LogY) := pow_two q11EdgeS004G012082E0LogY
  have hBridge10 : (q11EdgeS004G012082E0LogY ^ 2) = N3.frac (90774216562183831431049) (6251554363174779716249481) := hBridge9.trans hBridge8
  have hInt11 : (39081931955729625564397237833283455092717032769361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6251554363174779716249481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (244322822239141392523167837636990921955706860654201958587820747133808951641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (8239958392478249408109922387662117523241240401 : Int) * (90774216562183831431049 : Int) * (244322822239141392523167837636990921955706860654201958587820747133808951641 : Int) = (747975767582204766989491908104952357197015674335660778101769664610649 : Int) * 39081931955729625564397237833283455092717032769361 * 6251554363174779716249481 := rfl
  have hBridge15 : (q11EdgeS004G012082E0LogP2 * (q11EdgeS004G012082E0LogY ^ 2)) = N3.frac (747975767582204766989491908104952357197015674335660778101769664610649) (244322822239141392523167837636990921955706860654201958587820747133808951641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (244322822239141392523167837636990921955706860654201958587820747133808951641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (244322822239141392523167837636990921955706860654201958587820747133808951641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (747975767582204766989491908104952357197015674335660778101769664610649 : Int) * 244322822239141392523167837636990921955706860654201958587820747133808951641 = (747975767582204766989491908104952357197015674335660778101769664610649 : Int) * 244322822239141392523167837636990921955706860654201958587820747133808951641 := rfl
  have hBridge19 : (q11EdgeS004G012082E0LogP2 * (q11EdgeS004G012082E0LogY ^ 2)) = q11EdgeS004G012082E0LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G012082E0LogY ^ 2) 2 q11EdgeS004G012082E0LogP2 q11EdgeS004G012082E0LogP3 q11EdgeS004G012082E0LogP2_exact hBridge19
theorem q11EdgeS004G012082E0LogP4_exact : (q11EdgeS004G012082E0LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G012082E0LogP4 := by
  have hBridge1 : q11EdgeS004G012082E0LogP4 = N3.frac (67896914309772736111877498169727776189906619115761230156624675074020628896573490377074640801) (1527397405392280475346334992644893240174191537207320030377660806237777126513152610064761505020348321) := rfl
  have hBridge2 : q11EdgeS004G012082E0LogP3 = N3.frac (747975767582204766989491908104952357197015674335660778101769664610649) (244322822239141392523167837636990921955706860654201958587820747133808951641) := rfl
  have hBridge3 : q11EdgeS004G012082E0LogY = N3.frac (301287597757) (2500310853309) := rfl
  have hInt4 : (2500310853309 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2500310853309 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6251554363174779716249481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (301287597757 : Int) * (301287597757 : Int) * (6251554363174779716249481 : Int) = (90774216562183831431049 : Int) * 2500310853309 * 2500310853309 := rfl
  have hBridge8 : (q11EdgeS004G012082E0LogY * q11EdgeS004G012082E0LogY) = N3.frac (90774216562183831431049) (6251554363174779716249481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G012082E0LogY ^ 2) = (q11EdgeS004G012082E0LogY * q11EdgeS004G012082E0LogY) := pow_two q11EdgeS004G012082E0LogY
  have hBridge10 : (q11EdgeS004G012082E0LogY ^ 2) = N3.frac (90774216562183831431049) (6251554363174779716249481) := hBridge9.trans hBridge8
  have hInt11 : (244322822239141392523167837636990921955706860654201958587820747133808951641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6251554363174779716249481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1527397405392280475346334992644893240174191537207320030377660806237777126513152610064761505020348321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (747975767582204766989491908104952357197015674335660778101769664610649 : Int) * (90774216562183831431049 : Int) * (1527397405392280475346334992644893240174191537207320030377660806237777126513152610064761505020348321 : Int) = (67896914309772736111877498169727776189906619115761230156624675074020628896573490377074640801 : Int) * 244322822239141392523167837636990921955706860654201958587820747133808951641 * 6251554363174779716249481 := rfl
  have hBridge15 : (q11EdgeS004G012082E0LogP3 * (q11EdgeS004G012082E0LogY ^ 2)) = N3.frac (67896914309772736111877498169727776189906619115761230156624675074020628896573490377074640801) (1527397405392280475346334992644893240174191537207320030377660806237777126513152610064761505020348321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1527397405392280475346334992644893240174191537207320030377660806237777126513152610064761505020348321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1527397405392280475346334992644893240174191537207320030377660806237777126513152610064761505020348321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (67896914309772736111877498169727776189906619115761230156624675074020628896573490377074640801 : Int) * 1527397405392280475346334992644893240174191537207320030377660806237777126513152610064761505020348321 = (67896914309772736111877498169727776189906619115761230156624675074020628896573490377074640801 : Int) * 1527397405392280475346334992644893240174191537207320030377660806237777126513152610064761505020348321 := rfl
  have hBridge19 : (q11EdgeS004G012082E0LogP3 * (q11EdgeS004G012082E0LogY ^ 2)) = q11EdgeS004G012082E0LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G012082E0LogY ^ 2) 3 q11EdgeS004G012082E0LogP3 q11EdgeS004G012082E0LogP4 q11EdgeS004G012082E0LogP3_exact hBridge19
theorem q11EdgeS004G012082E0LogP5_exact : (q11EdgeS004G012082E0LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G012082E0LogP5 := by
  have hBridge1 : q11EdgeS004G012082E0LogP5 = N3.frac (6163289203459348687744222727439038469103973617559113776302701200052716915939438967449000550656949608002735473630249) (9548607913981948817285750741496804202205389514094103969299354257894411547632121086579469258015810533694030341799438355471401) := rfl
  have hBridge2 : q11EdgeS004G012082E0LogP4 = N3.frac (67896914309772736111877498169727776189906619115761230156624675074020628896573490377074640801) (1527397405392280475346334992644893240174191537207320030377660806237777126513152610064761505020348321) := rfl
  have hBridge3 : q11EdgeS004G012082E0LogY = N3.frac (301287597757) (2500310853309) := rfl
  have hInt4 : (2500310853309 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2500310853309 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6251554363174779716249481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (301287597757 : Int) * (301287597757 : Int) * (6251554363174779716249481 : Int) = (90774216562183831431049 : Int) * 2500310853309 * 2500310853309 := rfl
  have hBridge8 : (q11EdgeS004G012082E0LogY * q11EdgeS004G012082E0LogY) = N3.frac (90774216562183831431049) (6251554363174779716249481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G012082E0LogY ^ 2) = (q11EdgeS004G012082E0LogY * q11EdgeS004G012082E0LogY) := pow_two q11EdgeS004G012082E0LogY
  have hBridge10 : (q11EdgeS004G012082E0LogY ^ 2) = N3.frac (90774216562183831431049) (6251554363174779716249481) := hBridge9.trans hBridge8
  have hInt11 : (1527397405392280475346334992644893240174191537207320030377660806237777126513152610064761505020348321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6251554363174779716249481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (9548607913981948817285750741496804202205389514094103969299354257894411547632121086579469258015810533694030341799438355471401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (67896914309772736111877498169727776189906619115761230156624675074020628896573490377074640801 : Int) * (90774216562183831431049 : Int) * (9548607913981948817285750741496804202205389514094103969299354257894411547632121086579469258015810533694030341799438355471401 : Int) = (6163289203459348687744222727439038469103973617559113776302701200052716915939438967449000550656949608002735473630249 : Int) * 1527397405392280475346334992644893240174191537207320030377660806237777126513152610064761505020348321 * 6251554363174779716249481 := rfl
  have hBridge15 : (q11EdgeS004G012082E0LogP4 * (q11EdgeS004G012082E0LogY ^ 2)) = N3.frac (6163289203459348687744222727439038469103973617559113776302701200052716915939438967449000550656949608002735473630249) (9548607913981948817285750741496804202205389514094103969299354257894411547632121086579469258015810533694030341799438355471401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (9548607913981948817285750741496804202205389514094103969299354257894411547632121086579469258015810533694030341799438355471401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (9548607913981948817285750741496804202205389514094103969299354257894411547632121086579469258015810533694030341799438355471401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (6163289203459348687744222727439038469103973617559113776302701200052716915939438967449000550656949608002735473630249 : Int) * 9548607913981948817285750741496804202205389514094103969299354257894411547632121086579469258015810533694030341799438355471401 = (6163289203459348687744222727439038469103973617559113776302701200052716915939438967449000550656949608002735473630249 : Int) * 9548607913981948817285750741496804202205389514094103969299354257894411547632121086579469258015810533694030341799438355471401 := rfl
  have hBridge19 : (q11EdgeS004G012082E0LogP4 * (q11EdgeS004G012082E0LogY ^ 2)) = q11EdgeS004G012082E0LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G012082E0LogY ^ 2) 4 q11EdgeS004G012082E0LogP4 q11EdgeS004G012082E0LogP5 q11EdgeS004G012082E0LogP4_exact hBridge19
theorem q11EdgeS004G012082E0LogP6_exact : (q11EdgeS004G012082E0LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G012082E0LogP6 := by
  have hBridge1 : q11EdgeS004G012082E0LogP6 = N3.frac (559467748890188403619005372515479078359160355575729505409787255719012547169777323092894881579395539787313374235228085484807983476764201201) (59693641466899083813728738560134701439184704273057874423962144434416760712460117105646200069477893314043940548878553603888390991703827193263476592881) := rfl
  have hBridge2 : q11EdgeS004G012082E0LogP5 = N3.frac (6163289203459348687744222727439038469103973617559113776302701200052716915939438967449000550656949608002735473630249) (9548607913981948817285750741496804202205389514094103969299354257894411547632121086579469258015810533694030341799438355471401) := rfl
  have hBridge3 : q11EdgeS004G012082E0LogY = N3.frac (301287597757) (2500310853309) := rfl
  have hInt4 : (2500310853309 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2500310853309 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6251554363174779716249481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (301287597757 : Int) * (301287597757 : Int) * (6251554363174779716249481 : Int) = (90774216562183831431049 : Int) * 2500310853309 * 2500310853309 := rfl
  have hBridge8 : (q11EdgeS004G012082E0LogY * q11EdgeS004G012082E0LogY) = N3.frac (90774216562183831431049) (6251554363174779716249481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G012082E0LogY ^ 2) = (q11EdgeS004G012082E0LogY * q11EdgeS004G012082E0LogY) := pow_two q11EdgeS004G012082E0LogY
  have hBridge10 : (q11EdgeS004G012082E0LogY ^ 2) = N3.frac (90774216562183831431049) (6251554363174779716249481) := hBridge9.trans hBridge8
  have hInt11 : (9548607913981948817285750741496804202205389514094103969299354257894411547632121086579469258015810533694030341799438355471401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6251554363174779716249481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (59693641466899083813728738560134701439184704273057874423962144434416760712460117105646200069477893314043940548878553603888390991703827193263476592881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (6163289203459348687744222727439038469103973617559113776302701200052716915939438967449000550656949608002735473630249 : Int) * (90774216562183831431049 : Int) * (59693641466899083813728738560134701439184704273057874423962144434416760712460117105646200069477893314043940548878553603888390991703827193263476592881 : Int) = (559467748890188403619005372515479078359160355575729505409787255719012547169777323092894881579395539787313374235228085484807983476764201201 : Int) * 9548607913981948817285750741496804202205389514094103969299354257894411547632121086579469258015810533694030341799438355471401 * 6251554363174779716249481 := rfl
  have hBridge15 : (q11EdgeS004G012082E0LogP5 * (q11EdgeS004G012082E0LogY ^ 2)) = N3.frac (559467748890188403619005372515479078359160355575729505409787255719012547169777323092894881579395539787313374235228085484807983476764201201) (59693641466899083813728738560134701439184704273057874423962144434416760712460117105646200069477893314043940548878553603888390991703827193263476592881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (59693641466899083813728738560134701439184704273057874423962144434416760712460117105646200069477893314043940548878553603888390991703827193263476592881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (59693641466899083813728738560134701439184704273057874423962144434416760712460117105646200069477893314043940548878553603888390991703827193263476592881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (559467748890188403619005372515479078359160355575729505409787255719012547169777323092894881579395539787313374235228085484807983476764201201 : Int) * 59693641466899083813728738560134701439184704273057874423962144434416760712460117105646200069477893314043940548878553603888390991703827193263476592881 = (559467748890188403619005372515479078359160355575729505409787255719012547169777323092894881579395539787313374235228085484807983476764201201 : Int) * 59693641466899083813728738560134701439184704273057874423962144434416760712460117105646200069477893314043940548878553603888390991703827193263476592881 := rfl
  have hBridge19 : (q11EdgeS004G012082E0LogP5 * (q11EdgeS004G012082E0LogY ^ 2)) = q11EdgeS004G012082E0LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G012082E0LogY ^ 2) 5 q11EdgeS004G012082E0LogP5 q11EdgeS004G012082E0LogP6 q11EdgeS004G012082E0LogP5_exact hBridge19
def q11EdgeS004G012082E0LogPositive : QI := ⟨((1790523024035 : Rat) / 1099511627776), ((895261512021 : Rat) / 549755813888)⟩
theorem q11EdgeS004G012082E0LogPositive_exact : logPos q11EdgeS004G012082E0LogArgument q11EdgeS004G012082E0LogK = q11EdgeS004G012082E0LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G012082E0LogArgument q11EdgeS004G012082E0LogK q11EdgeS004G012082E0LogDown q11EdgeS004G012082E0LogUp q11EdgeS004G012082E0LogY q11EdgeS004G012082E0LogH0 q11EdgeS004G012082E0LogP6 q11EdgeS004G012082E0LogPositive
    q11EdgeS004G012082E0LogDown_exact q11EdgeS004G012082E0LogUp_exact q11EdgeS004G012082E0LogY_exact q11EdgeS004G012082E0LogH0_exact q11EdgeS004G012082E0LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G012082E0LogDown = N3.frac (1400799225533) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G012082E0LogUp = N3.frac (700399612767) (549755813888) := rfl
  have hBridge6 : q11EdgeS004G012082E0LogY = N3.frac (301287597757) (2500310853309) := rfl
  have hBridge7 : q11EdgeS004G012082E0LogH0 = N3.frac (1231387963020858962319221418576242417382017231983694594329793567252660186827408857583738323096974802685335032121922909328802724) (1225404682294350098218338011825423205949691654308743342726750463096449481946122206111031888112029018490733893864261255618829795) := rfl
  have hBridge8 : q11EdgeS004G012082E0LogP6 = N3.frac (559467748890188403619005372515479078359160355575729505409787255719012547169777323092894881579395539787313374235228085484807983476764201201) (59693641466899083813728738560134701439184704273057874423962144434416760712460117105646200069477893314043940548878553603888390991703827193263476592881) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1400799225533 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1400799225532 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G012082E0LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (2500310853309 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2500310853308 rfl
  have hInt15 : (0 : Int) * 2500310853309 ≤ (301287597757 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 301287597757 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS004G012082E0LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2500310853309 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1225404682294350098218338011825423205949691654308743342726750463096449481946122206111031888112029018490733893864261255618829795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (3063892626836230537985880674939014428808123985910129913792594489205394518572919803125067714563896688209936601477399299455224095584483541655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (301287597757 : Int) * (1231387963020858962319221418576242417382017231983694594329793567252660186827408857583738323096974802685335032121922909328802724 : Int) * (3063892626836230537985880674939014428808123985910129913792594489205394518572919803125067714563896688209936601477399299455224095584483541655 : Int) = (371001921285440145639862002589417853084714512795145932119170137291265609957064829866268250833587046855023664600730583687219497962917890068 : Int) * 2500310853309 * 1225404682294350098218338011825423205949691654308743342726750463096449481946122206111031888112029018490733893864261255618829795 := rfl
  have hBridge21 : (q11EdgeS004G012082E0LogY * q11EdgeS004G012082E0LogH0) = N3.frac (371001921285440145639862002589417853084714512795145932119170137291265609957064829866268250833587046855023664600730583687219497962917890068) (3063892626836230537985880674939014428808123985910129913792594489205394518572919803125067714563896688209936601477399299455224095584483541655) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (3063892626836230537985880674939014428808123985910129913792594489205394518572919803125067714563896688209936601477399299455224095584483541655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (3063892626836230537985880674939014428808123985910129913792594489205394518572919803125067714563896688209936601477399299455224095584483541655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (371001921285440145639862002589417853084714512795145932119170137291265609957064829866268250833587046855023664600730583687219497962917890068 : Int) * (3063892626836230537985880674939014428808123985910129913792594489205394518572919803125067714563896688209936601477399299455224095584483541655 : Int) = (742003842570880291279724005178835706169429025590291864238340274582531219914129659732536501667174093710047329201461167374438995925835780136 : Int) * 1 * 3063892626836230537985880674939014428808123985910129913792594489205394518572919803125067714563896688209936601477399299455224095584483541655 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS004G012082E0LogY * q11EdgeS004G012082E0LogH0)) = N3.frac (742003842570880291279724005178835706169429025590291864238340274582531219914129659732536501667174093710047329201461167374438995925835780136) (3063892626836230537985880674939014428808123985910129913792594489205394518572919803125067714563896688209936601477399299455224095584483541655) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2500310853309 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (59693641466899083813728738560134701439184704273057874423962144434416760712460117105646200069477893314043940548878553603888390991703827193263476592881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (149252659633223954728494412318346567365389858310230152539718556187530076164702822189048317797569606518148870907287402184347880060866024909389681616410241104693229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (301287597757 : Int) * (559467748890188403619005372515479078359160355575729505409787255719012547169777323092894881579395539787313374235228085484807983476764201201 : Int) * (149252659633223954728494412318346567365389858310230152539718556187530076164702822189048317797569606518148870907287402184347880060866024909389681616410241104693229 : Int) = (168560694085641366913508853754865603816823788786961483377740538152014750128923858907272340225977072250639961228289806918696038060129635007384304306157 : Int) * 2500310853309 * 59693641466899083813728738560134701439184704273057874423962144434416760712460117105646200069477893314043940548878553603888390991703827193263476592881 := rfl
  have hBridge31 : (q11EdgeS004G012082E0LogY * q11EdgeS004G012082E0LogP6) = N3.frac (168560694085641366913508853754865603816823788786961483377740538152014750128923858907272340225977072250639961228289806918696038060129635007384304306157) (149252659633223954728494412318346567365389858310230152539718556187530076164702822189048317797569606518148870907287402184347880060866024909389681616410241104693229) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2500310853309 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2500310853309 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (6251554363174779716249481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (301287597757 : Int) * (301287597757 : Int) * (6251554363174779716249481 : Int) = (90774216562183831431049 : Int) * 2500310853309 * 2500310853309 := rfl
  have hBridge36 : (q11EdgeS004G012082E0LogY * q11EdgeS004G012082E0LogY) = N3.frac (90774216562183831431049) (6251554363174779716249481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS004G012082E0LogY ^ 2) = (q11EdgeS004G012082E0LogY * q11EdgeS004G012082E0LogY) := pow_two q11EdgeS004G012082E0LogY
  have hBridge38 : (q11EdgeS004G012082E0LogY ^ 2) = N3.frac (90774216562183831431049) (6251554363174779716249481) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (6251554363174779716249481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (6251554363174779716249481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 6251554363174779716249481 - (90774216562183831431049 : Int) * 1) * (6251554363174779716249481 : Int) = (6160780146612595884818432 : Int) * 1 * 6251554363174779716249481 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS004G012082E0LogY ^ 2)) = N3.frac (6160780146612595884818432) (6251554363174779716249481) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (149252659633223954728494412318346567365389858310230152539718556187530076164702822189048317797569606518148870907287402184347880060866024909389681616410241104693229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (6251554363174779716249481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (147085471689080757713982257380530746782256596196553252075604814026415248250607899080569565735106715464363494131937195761733178077003613421789375120864900638834688 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (6160780146612595884818432 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (168560694085641366913508853754865603816823788786961483377740538152014750128923858907272340225977072250639961228289806918696038060129635007384304306157 : Int) * 6251554363174779716249481 * (147085471689080757713982257380530746782256596196553252075604814026415248250607899080569565735106715464363494131937195761733178077003613421789375120864900638834688 : Int) = (168560694085641366913508853754865603816823788786961483377740538152014750128923858907272340225977072250639961228289806918696038060129635007384304306157 : Int) * 149252659633223954728494412318346567365389858310230152539718556187530076164702822189048317797569606518148870907287402184347880060866024909389681616410241104693229 * (6160780146612595884818432 : Int) := rfl
  have hBridge49 : ((q11EdgeS004G012082E0LogY * q11EdgeS004G012082E0LogP6) / ((1 : Rat) - (q11EdgeS004G012082E0LogY ^ 2))) = N3.frac (168560694085641366913508853754865603816823788786961483377740538152014750128923858907272340225977072250639961228289806918696038060129635007384304306157) (147085471689080757713982257380530746782256596196553252075604814026415248250607899080569565735106715464363494131937195761733178077003613421789375120864900638834688) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (147085471689080757713982257380530746782256596196553252075604814026415248250607899080569565735106715464363494131937195761733178077003613421789375120864900638834688 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (73542735844540378856991128690265373391128298098276626037802407013207624125303949540284782867553357732181747065968597880866589038501806710894687560432450319417344 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (168560694085641366913508853754865603816823788786961483377740538152014750128923858907272340225977072250639961228289806918696038060129635007384304306157 : Int) * (73542735844540378856991128690265373391128298098276626037802407013207624125303949540284782867553357732181747065968597880866589038501806710894687560432450319417344 : Int) = (168560694085641366913508853754865603816823788786961483377740538152014750128923858907272340225977072250639961228289806918696038060129635007384304306157 : Int) * 1 * 147085471689080757713982257380530746782256596196553252075604814026415248250607899080569565735106715464363494131937195761733178077003613421789375120864900638834688 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS004G012082E0LogY * q11EdgeS004G012082E0LogP6) / ((1 : Rat) - (q11EdgeS004G012082E0LogY ^ 2)))) = N3.frac (168560694085641366913508853754865603816823788786961483377740538152014750128923858907272340225977072250639961228289806918696038060129635007384304306157) (73542735844540378856991128690265373391128298098276626037802407013207624125303949540284782867553357732181747065968597880866589038501806710894687560432450319417344) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge60 : (q11EdgeS004G012082E0LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS004G012082E0LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS004G012082E0LogK : Rat) = N3.frac (2) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS004G012082E0LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((700399612767 : Int) * 1099511627776 - (1400799225533 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge70 : (q11EdgeS004G012082E0LogUp - q11EdgeS004G012082E0LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1400799225533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1400799225533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 1099511627776 * (1400799225533 : Int) = (1 : Int) * 1099511627776 * (1400799225533 : Int) := rfl
  have hBridge76 : ((q11EdgeS004G012082E0LogUp - q11EdgeS004G012082E0LogDown) / q11EdgeS004G012082E0LogDown) = N3.frac (1) (1400799225533) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (3063892626836230537985880674939014428808123985910129913792594489205394518572919803125067714563896688209936601477399299455224095584483541655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (73542735844540378856991128690265373391128298098276626037802407013207624125303949540284782867553357732181747065968597880866589038501806710894687560432450319417344 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (28313953300148045859941584545752168755584394767836501024553926700084935288242020573009641404008042726889972620397910184133636779823195583694454710766493372975677440 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((742003842570880291279724005178835706169429025590291864238340274582531219914129659732536501667174093710047329201461167374438995925835780136 : Int) * 73542735844540378856991128690265373391128298098276626037802407013207624125303949540284782867553357732181747065968597880866589038501806710894687560432450319417344 - (168560694085641366913508853754865603816823788786961483377740538152014750128923858907272340225977072250639961228289806918696038060129635007384304306157 : Int) * 3063892626836230537985880674939014428808123985910129913792594489205394518572919803125067714563896688209936601477399299455224095584483541655) * (28313953300148045859941584545752168755584394767836501024553926700084935288242020573009641404008042726889972620397910184133636779823195583694454710766493372975677440 : Int) = (6856983812966510227882836349302833463422933593826942651201963496354451757269171696867321420414683284907537379656546472918712855797037992199069997033381326990529683 : Int) * 3063892626836230537985880674939014428808123985910129913792594489205394518572919803125067714563896688209936601477399299455224095584483541655 * 73542735844540378856991128690265373391128298098276626037802407013207624125303949540284782867553357732181747065968597880866589038501806710894687560432450319417344 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS004G012082E0LogY * q11EdgeS004G012082E0LogH0)) - ((2 : Rat) * ((q11EdgeS004G012082E0LogY * q11EdgeS004G012082E0LogP6) / ((1 : Rat) - (q11EdgeS004G012082E0LogY ^ 2))))) = N3.frac (6856983812966510227882836349302833463422933593826942651201963496354451757269171696867321420414683284907537379656546472918712855797037992199069997033381326990529683) (28313953300148045859941584545752168755584394767836501024553926700084935288242020573009641404008042726889972620397910184133636779823195583694454710766493372975677440) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS004G012082E0LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (28313953300148045859941584545752168755584394767836501024553926700084935288242020573009641404008042726889972620397910184133636779823195583694454710766493372975677440 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (2700229005827717386240156607222763896521033741744661428885834379204267052482797677327121868515781662644383680381575601971973112089461859101720305515908562944000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((6856983812966510227882836349302833463422933593826942651201963496354451757269171696867321420414683284907537379656546472918712855797037992199069997033381326990529683 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 28313953300148045859941584545752168755584394767836501024553926700084935288242020573009641404008042726889972620397910184133636779823195583694454710766493372975677440) * (2700229005827717386240156607222763896521033741744661428885834379204267052482797677327121868515781662644383680381575601971973112089461859101720305515908562944000000000000000000000 : Int) = (4397245179555288701198671012539674737462112962549324128488642166925104243210492404226756678379425134813034280891276798921248170603205223900106623952427014631134269827378252059171 : Int) * 28313953300148045859941584545752168755584394767836501024553926700084935288242020573009641404008042726889972620397910184133636779823195583694454710766493372975677440 * 500000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS004G012082E0LogY * q11EdgeS004G012082E0LogH0)) - ((2 : Rat) * ((q11EdgeS004G012082E0LogY * q11EdgeS004G012082E0LogP6) / ((1 : Rat) - (q11EdgeS004G012082E0LogY ^ 2))))) + ((q11EdgeS004G012082E0LogK : Rat) * L2.lo)) = N3.frac (4397245179555288701198671012539674737462112962549324128488642166925104243210492404226756678379425134813034280891276798921248170603205223900106623952427014631134269827378252059171) (2700229005827717386240156607222763896521033741744661428885834379204267052482797677327121868515781662644383680381575601971973112089461859101720305515908562944000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (3063892626836230537985880674939014428808123985910129913792594489205394518572919803125067714563896688209936601477399299455224095584483541655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (73542735844540378856991128690265373391128298098276626037802407013207624125303949540284782867553357732181747065968597880866589038501806710894687560432450319417344 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (28313953300148045859941584545752168755584394767836501024553926700084935288242020573009641404008042726889972620397910184133636779823195583694454710766493372975677440 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((742003842570880291279724005178835706169429025590291864238340274582531219914129659732536501667174093710047329201461167374438995925835780136 : Int) * 73542735844540378856991128690265373391128298098276626037802407013207624125303949540284782867553357732181747065968597880866589038501806710894687560432450319417344 + (168560694085641366913508853754865603816823788786961483377740538152014750128923858907272340225977072250639961228289806918696038060129635007384304306157 : Int) * 3063892626836230537985880674939014428808123985910129913792594489205394518572919803125067714563896688209936601477399299455224095584483541655) * (28313953300148045859941584545752168755584394767836501024553926700084935288242020573009641404008042726889972620397910184133636779823195583694454710766493372975677440 : Int) = (6856983813096301962328780201826235280814180108765896968567923838555311971646223054466592791773282986881539725289539243064496007124433941505369815989067241306270573 : Int) * 3063892626836230537985880674939014428808123985910129913792594489205394518572919803125067714563896688209936601477399299455224095584483541655 * 73542735844540378856991128690265373391128298098276626037802407013207624125303949540284782867553357732181747065968597880866589038501806710894687560432450319417344 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS004G012082E0LogY * q11EdgeS004G012082E0LogH0)) + ((2 : Rat) * ((q11EdgeS004G012082E0LogY * q11EdgeS004G012082E0LogP6) / ((1 : Rat) - (q11EdgeS004G012082E0LogY ^ 2))))) = N3.frac (6856983813096301962328780201826235280814180108765896968567923838555311971646223054466592791773282986881539725289539243064496007124433941505369815989067241306270573) (28313953300148045859941584545752168755584394767836501024553926700084935288242020573009641404008042726889972620397910184133636779823195583694454710766493372975677440) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (28313953300148045859941584545752168755584394767836501024553926700084935288242020573009641404008042726889972620397910184133636779823195583694454710766493372975677440 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1400799225533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (28313953300148045859941584545752168755584394767836501024553926700084935288242020573009641404008042726889972620397910184133636779823195583694454710766493372975677440 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((6856983813096301962328780201826235280814180108765896968567923838555311971646223054466592791773282986881539725289539243064496007124433941505369815989067241306270573 : Int) * 1400799225533 + (1 : Int) * 28313953300148045859941584545752168755584394767836501024553926700084935288242020573009641404008042726889972620397910184133636779823195583694454710766493372975677440) * (28313953300148045859941584545752168755584394767836501024553926700084935288242020573009641404008042726889972620397910184133636779823195583694454710766493372975677440 : Int) = (6856983813116514675745561732104992415982622692470784796195849095937482328369106117994091065277005878808841970427230460706345067385748754597547533467147464612326253 : Int) * 28313953300148045859941584545752168755584394767836501024553926700084935288242020573009641404008042726889972620397910184133636779823195583694454710766493372975677440 * 1400799225533 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS004G012082E0LogY * q11EdgeS004G012082E0LogH0)) + ((2 : Rat) * ((q11EdgeS004G012082E0LogY * q11EdgeS004G012082E0LogP6) / ((1 : Rat) - (q11EdgeS004G012082E0LogY ^ 2))))) + ((q11EdgeS004G012082E0LogUp - q11EdgeS004G012082E0LogDown) / q11EdgeS004G012082E0LogDown)) = N3.frac (6856983813116514675745561732104992415982622692470784796195849095937482328369106117994091065277005878808841970427230460706345067385748754597547533467147464612326253) (28313953300148045859941584545752168755584394767836501024553926700084935288242020573009641404008042726889972620397910184133636779823195583694454710766493372975677440) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS004G012082E0LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (28313953300148045859941584545752168755584394767836501024553926700084935288242020573009641404008042726889972620397910184133636779823195583694454710766493372975677440 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (2700229005827717386240156607222763896521033741744661428885834379204267052482797677327121868515781662644383680381575601971973112089461859101720305515908562944000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((6856983813116514675745561732104992415982622692470784796195849095937482328369106117994091065277005878808841970427230460706345067385748754597547533467147464612326253 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 28313953300148045859941584545752168755584394767836501024553926700084935288242020573009641404008042726889972620397910184133636779823195583694454710766493372975677440) * (2700229005827717386240156607222763896521033741744661428885834379204267052482797677327121868515781662644383680381575601971973112089461859101720305515908562944000000000000000000000 : Int) = (4397245179569594240131409630379722101151494778243689294437991988885429825061406622607392847378029588381237622716638057737148225232484034665062603299027788327002330837885166841309 : Int) * 28313953300148045859941584545752168755584394767836501024553926700084935288242020573009641404008042726889972620397910184133636779823195583694454710766493372975677440 * 250000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS004G012082E0LogY * q11EdgeS004G012082E0LogH0)) + ((2 : Rat) * ((q11EdgeS004G012082E0LogY * q11EdgeS004G012082E0LogP6) / ((1 : Rat) - (q11EdgeS004G012082E0LogY ^ 2))))) + ((q11EdgeS004G012082E0LogUp - q11EdgeS004G012082E0LogDown) / q11EdgeS004G012082E0LogDown)) + ((q11EdgeS004G012082E0LogK : Rat) * L2.hi)) = N3.frac (4397245179569594240131409630379722101151494778243689294437991988885429825061406622607392847378029588381237622716638057737148225232484034665062603299027788327002330837885166841309) (2700229005827717386240156607222763896521033741744661428885834379204267052482797677327121868515781662644383680381575601971973112089461859101720305515908562944000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (2700229005827717386240156607222763896521033741744661428885834379204267052482797677327121868515781662644383680381575601971973112089461859101720305515908562944000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (1790523024035 : Int) * 2700229005827717386240156607222763896521033741744661428885834379204267052482797677327121868515781662644383680381575601971973112089461859101720305515908562944000000000000000000000 ≤ (4397245179555288701198671012539674737462112962549324128488642166925104243210492404226756678379425134813034280891276798921248170603205223900106623952427014631134269827378252059171 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1338703012500340248914943478892119328074700737291250256822115343638147549012614120183596005585505398835715720051410919459062118787443218784246719872586868077864452040730079133696 rfl
  have hInt114 : (4397245179555288701198671012539674737462112962549324128488642166925104243210492404226756678379425134813034280891276798921248170603205223900106623952427014631134269827378252059171 : Int) * 1099511627776 < ((1790523024035 : Int)+1) * 2700229005827717386240156607222763896521033741744661428885834379204267052482797677327121868515781662644383680381575601971973112089461859101720305515908562944000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1361525993327377137325213128330644568446333004453411172063719035566119503470183557143525862930276263808667960330164682512910993302018640317473585643321694866135547959269920866303 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS004G012082E0LogY * q11EdgeS004G012082E0LogH0)) - ((2 : Rat) * ((q11EdgeS004G012082E0LogY * q11EdgeS004G012082E0LogP6) / ((1 : Rat) - (q11EdgeS004G012082E0LogY ^ 2))))) + ((q11EdgeS004G012082E0LogK : Rat) * L2.lo))) = N3.frac (1790523024035) 1099511627776 := root129_rdn_cert (1790523024035 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (2700229005827717386240156607222763896521033741744661428885834379204267052482797677327121868515781662644383680381575601971973112089461859101720305515908562944000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((1790523024042 : Int)-1) * 2700229005827717386240156607222763896521033741744661428885834379204267052482797677327121868515781662644383680381575601971973112089461859101720305515908562944000000000000000000000 < (4397245179569594240131409630379722101151494778243689294437991988885429825061406622607392847378029588381237622716638057737148225232484034665062603299027788327002330837885166841309 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 866435375682415410320873886605212970234365610745272795960480860245560439551840990297075409629083229135314437680656683592892899372892652539178465542030817405201763052998868598783 rfl
  have hInt118 : (4397245179569594240131409630379722101151494778243689294437991988885429825061406622607392847378029588381237622716638057737148225232484034665062603299027788327002330837885166841309 : Int) * 1099511627776 ≤ (1790523024042 : Int) * 2700229005827717386240156607222763896521033741744661428885834379204267052482797677327121868515781662644383680381575601971973112089461859101720305515908562944000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1833793630145301975919282720617550926286668130999388632925353518958706612930956687030046458886698433509069242700918918379080212716569206562541839973877745538798236947001131401216 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS004G012082E0LogY * q11EdgeS004G012082E0LogH0)) + ((2 : Rat) * ((q11EdgeS004G012082E0LogY * q11EdgeS004G012082E0LogP6) / ((1 : Rat) - (q11EdgeS004G012082E0LogY ^ 2))))) + ((q11EdgeS004G012082E0LogUp - q11EdgeS004G012082E0LogDown) / q11EdgeS004G012082E0LogDown)) + ((q11EdgeS004G012082E0LogK : Rat) * L2.hi))) = N3.frac (1790523024042) 1099511627776 := root129_rup_cert (1790523024042 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS004G012082E0LogPositive.lo = N3.frac (1790523024035) (1099511627776) := rfl
  have hBridge121 : q11EdgeS004G012082E0LogPositive.hi = N3.frac (895261512021) (549755813888) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1790523024035 : Int) * 1099511627776 = (1790523024035 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS004G012082E0LogY * q11EdgeS004G012082E0LogH0)) - ((2 : Rat) * ((q11EdgeS004G012082E0LogY * q11EdgeS004G012082E0LogP6) / ((1 : Rat) - (q11EdgeS004G012082E0LogY ^ 2))))) + ((q11EdgeS004G012082E0LogK : Rat) * L2.lo))) = q11EdgeS004G012082E0LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1790523024042 : Int) * 549755813888 = (895261512021 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS004G012082E0LogY * q11EdgeS004G012082E0LogH0)) + ((2 : Rat) * ((q11EdgeS004G012082E0LogY * q11EdgeS004G012082E0LogP6) / ((1 : Rat) - (q11EdgeS004G012082E0LogY ^ 2))))) + ((q11EdgeS004G012082E0LogUp - q11EdgeS004G012082E0LogDown) / q11EdgeS004G012082E0LogDown)) + ((q11EdgeS004G012082E0LogK : Rat) * L2.hi))) = q11EdgeS004G012082E0LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS004G012082E0LogValue : QI := ⟨((1790523024035 : Rat) / 1099511627776), ((895261512021 : Rat) / 549755813888)⟩
theorem q11EdgeS004G012082E0LogValue_exact : logI q11EdgeS004G012082E0LogArgument = q11EdgeS004G012082E0LogValue := by
  refine q11LogI082_exact q11EdgeS004G012082E0LogArgument q11EdgeS004G012082E0LogK q11EdgeS004G012082E0LogPositive q11EdgeS004G012082E0LogValue q11EdgeS004G012082E0LogK_exact q11EdgeS004G012082E0LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G012082E0LogArgument = N3.frac (157367254075624510857837621110012015148792641) (30880072342533258745447043090881716025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (30880072342533258745447043090881716025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 30880072342533258745447043090881716024999999 rfl
  have hInt7 : (0 : Int) * 30880072342533258745447043090881716025000000 < (157367254075624510857837621110012015148792641 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 157367254075624510857837621110012015148792640 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G012082E0LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G012082E0LogPositive.lo = N3.frac (1790523024035) (1099511627776) := rfl
  have hBridge10 : q11EdgeS004G012082E0LogPositive.hi = N3.frac (895261512021) (549755813888) := rfl
  have hBridge11 : q11EdgeS004G012082E0LogValue.lo = N3.frac (1790523024035) (1099511627776) := rfl
  have hBridge12 : q11EdgeS004G012082E0LogValue.hi = N3.frac (895261512021) (549755813888) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1790523024035 : Int) * 1099511627776 = (1790523024035 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS004G012082E0LogPositive.lo = q11EdgeS004G012082E0LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (895261512021 : Int) * 549755813888 = (895261512021 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS004G012082E0LogPositive.hi = q11EdgeS004G012082E0LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G012082E0AtanMagnitude : Rat := ((11948340987438316809121 : Rat) / 3821570583350000000000)
def q11EdgeS004G012082E0AtanReduced : Rat := ((3821570583350000000000 : Rat) / 11948340987438316809121)
def q11EdgeS004G012082E0AtanRatio : Rat := ((3337941345961683190879 : Rat) / 51614934533103267236484)
def q11EdgeS004G012082E0AtanDown : Rat := ((35552746079 : Rat) / 549755813888)
def q11EdgeS004G012082E0AtanUp : Rat := ((71105492159 : Rat) / 1099511627776)
def q11EdgeS004G012082E0AtanIndex : Nat := 1
theorem q11EdgeS004G012082E0AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G012082E0AtanArgument = q11EdgeS004G012082E0AtanMagnitude := by
  have hBridge1 : q11EdgeS004G012082E0AtanArgument = N3.frac (11948340987438316809121) (3821570583350000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (3821570583350000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3821570583349999999999 rfl
  have hInt5 : (0 : Int) * 3821570583350000000000 ≤ (11948340987438316809121 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 11948340987438316809121 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS004G012082E0AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G012082E0AtanMagnitude = N3.frac (11948340987438316809121) (3821570583350000000000) := rfl
  have hInt8 : (3821570583350000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (3821570583350000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (11948340987438316809121 : Int) * 3821570583350000000000 = (11948340987438316809121 : Int) * 3821570583350000000000 := rfl
  have hBridge11 : q11EdgeS004G012082E0AtanArgument = q11EdgeS004G012082E0AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G012082E0AtanReduced_exact : q11AtanPArg082 q11EdgeS004G012082E0AtanMagnitude = q11EdgeS004G012082E0AtanReduced := by
  have hBridge1 : q11EdgeS004G012082E0AtanMagnitude = N3.frac (11948340987438316809121) (3821570583350000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (3821570583350000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3821570583349999999999 rfl
  have hInt5 : (1 : Int) * 3821570583350000000000 < (11948340987438316809121 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8126770404088316809120 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS004G012082E0AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (3821570583350000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (11948340987438316809121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (11948340987438316809121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 3821570583350000000000 * (11948340987438316809121 : Int) = (3821570583350000000000 : Int) * 1 * (11948340987438316809121 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS004G012082E0AtanMagnitude) = N3.frac (3821570583350000000000) (11948340987438316809121) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS004G012082E0AtanReduced = N3.frac (3821570583350000000000) (11948340987438316809121) := rfl
  have hInt14 : (11948340987438316809121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11948340987438316809121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3821570583350000000000 : Int) * 11948340987438316809121 = (3821570583350000000000 : Int) * 11948340987438316809121 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS004G012082E0AtanMagnitude) = q11EdgeS004G012082E0AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS004G012082E0AtanIndex_exact : atIdx q11EdgeS004G012082E0AtanReduced = q11EdgeS004G012082E0AtanIndex := by
  have hBridge1 : q11EdgeS004G012082E0AtanReduced = N3.frac (3821570583350000000000) (11948340987438316809121) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (11948340987438316809121 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11948340987438316809120 rfl
  have hInt12 : (1 : Int) * 11948340987438316809121 ≤ (3821570583350000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 18624223679361683190879 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS004G012082E0AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (11948340987438316809121 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11948340987438316809120 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (3821570583350000000000 : Int) * 8 < (3 : Int) * 11948340987438316809121 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5272458295514950427362 rfl
  have hBridge25 : q11EdgeS004G012082E0AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS004G012082E0AtanIndex]
theorem q11EdgeS004G012082E0AtanRatio_exact : (q11EdgeS004G012082E0AtanReduced - (q11EdgeS004G012082E0AtanIndex : Rat) / 4) / (1 + q11EdgeS004G012082E0AtanReduced * ((q11EdgeS004G012082E0AtanIndex : Rat) / 4)) = q11EdgeS004G012082E0AtanRatio := by
  have hBridge1 : q11EdgeS004G012082E0AtanReduced = N3.frac (3821570583350000000000) (11948340987438316809121) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS004G012082E0AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS004G012082E0AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS004G012082E0AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G012082E0AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (11948340987438316809121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (47793363949753267236484 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((3821570583350000000000 : Int) * 4 - (1 : Int) * 11948340987438316809121) * (47793363949753267236484 : Int) = (3337941345961683190879 : Int) * 11948340987438316809121 * 4 := rfl
  have hBridge16 : (q11EdgeS004G012082E0AtanReduced - ((q11EdgeS004G012082E0AtanIndex : Rat) / (4 : Rat))) = N3.frac (3337941345961683190879) (47793363949753267236484) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (11948340987438316809121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11948340987438316809121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3821570583350000000000 : Int) * (1 : Int) * (11948340987438316809121 : Int) = (955392645837500000000 : Int) * 11948340987438316809121 * 4 := rfl
  have hBridge22 : (q11EdgeS004G012082E0AtanReduced * ((q11EdgeS004G012082E0AtanIndex : Rat) / (4 : Rat))) = N3.frac (955392645837500000000) (11948340987438316809121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (11948340987438316809121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (11948340987438316809121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 11948340987438316809121 + (955392645837500000000 : Int) * 1) * (11948340987438316809121 : Int) = (12903733633275816809121 : Int) * 1 * 11948340987438316809121 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G012082E0AtanReduced * ((q11EdgeS004G012082E0AtanIndex : Rat) / (4 : Rat)))) = N3.frac (12903733633275816809121) (11948340987438316809121) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (47793363949753267236484 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (11948340987438316809121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (51614934533103267236484 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (12903733633275816809121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (3337941345961683190879 : Int) * 11948340987438316809121 * (51614934533103267236484 : Int) = (3337941345961683190879 : Int) * 47793363949753267236484 * (12903733633275816809121 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G012082E0AtanReduced - ((q11EdgeS004G012082E0AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G012082E0AtanReduced * ((q11EdgeS004G012082E0AtanIndex : Rat) / (4 : Rat))))) = N3.frac (3337941345961683190879) (51614934533103267236484) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G012082E0AtanRatio = N3.frac (3337941345961683190879) (51614934533103267236484) := rfl
  have hInt35 : (51614934533103267236484 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (51614934533103267236484 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (3337941345961683190879 : Int) * 51614934533103267236484 = (3337941345961683190879 : Int) * 51614934533103267236484 := rfl
  have hBridge38 : ((q11EdgeS004G012082E0AtanReduced - ((q11EdgeS004G012082E0AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G012082E0AtanReduced * ((q11EdgeS004G012082E0AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G012082E0AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G012082E0AtanDown_exact : rdn q11EdgeS004G012082E0AtanRatio = q11EdgeS004G012082E0AtanDown := by
  have hBridge1 : q11EdgeS004G012082E0AtanRatio = N3.frac (3337941345961683190879) (51614934533103267236484) := rfl
  have hInt2 : 0 < (51614934533103267236484 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (71105492158 : Int) * 51614934533103267236484 ≤ (3337941345961683190879 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 39884889440195612762632 rfl
  have hInt4 : (3337941345961683190879 : Int) * 1099511627776 < ((71105492158 : Int)+1) * 51614934533103267236484 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11730045092907654473851 rfl
  have hBridge5 : (rdn q11EdgeS004G012082E0AtanRatio) = N3.frac (71105492158) 1099511627776 := root129_rdn_cert (71105492158 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G012082E0AtanDown = N3.frac (35552746079) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (71105492158 : Int) * 549755813888 = (35552746079 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G012082E0AtanRatio) = q11EdgeS004G012082E0AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G012082E0AtanUp_exact : rup q11EdgeS004G012082E0AtanRatio = q11EdgeS004G012082E0AtanUp := by
  have hBridge1 : q11EdgeS004G012082E0AtanRatio = N3.frac (3337941345961683190879) (51614934533103267236484) := rfl
  have hInt2 : 0 < (51614934533103267236484 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((71105492159 : Int)-1) * 51614934533103267236484 < (3337941345961683190879 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 39884889440195612762631 rfl
  have hInt4 : (3337941345961683190879 : Int) * 1099511627776 ≤ (71105492159 : Int) * 51614934533103267236484 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 11730045092907654473852 rfl
  have hBridge5 : (rup q11EdgeS004G012082E0AtanRatio) = N3.frac (71105492159) 1099511627776 := root129_rup_cert (71105492159 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G012082E0AtanUp = N3.frac (71105492159) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (71105492159 : Int) * 1099511627776 = (71105492159 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G012082E0AtanRatio) = q11EdgeS004G012082E0AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G012082E0AtanH0 : Rat := ((8725638257613518399444141662728789747154462516706240676537662143848339570295860577062837076222235794860120026805153508357 : Rat) / (3465 * 2 ^ 390))
def q11EdgeS004G012082E0AtanH1 : Rat := ((9612862414349722423159479387835099276527434032720713690752569816933122151642392286326263853133883 : Rat) / (3465 * 2 ^ 312))
def q11EdgeS004G012082E0AtanH2 : Rat := ((19074674223028759755298837608281928656978253863103896625130512887281238917 : Rat) / (3465 * 2 ^ 234))
def q11EdgeS004G012082E0AtanH3 : Rat := ((9013726504706501005960679194351968697220822413759 : Rat) / (693 * 2 ^ 156))
def q11EdgeS004G012082E0AtanH4 : Rat := ((3313170024156409581573815 : Rat) / (99 * 2 ^ 78))
def q11EdgeS004G012082E0AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G012082E0AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G012082E0AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G012082E0AtanP1 : Rat := ((1263997753757849874241 : Rat) / (1 * 2 ^ 78))
def q11EdgeS004G012082E0AtanP2 : Rat := ((1597690321504890085878249592833099515326081 : Rat) / (1 * 2 ^ 156))
def q11EdgeS004G012082E0AtanP3 : Rat := ((2019476977582838056290628326363561835363329368888101537957379521 : Rat) / (1 * 2 ^ 234))
def q11EdgeS004G012082E0AtanP4 : Rat := ((2552614363430399048007990316601414377057301902648394761168881572854455071007758818561 : Rat) / (1 * 2 ^ 312))
def q11EdgeS004G012082E0AtanP5 : Rat := ((3226498821586048242886937074119247952221852017365801329747293956203497135943633647186853439214712586587201 : Rat) / (1 * 2 ^ 390))
def q11EdgeS004G012082E0AtanP6 : Rat := ((4078287262987114601336408051771148150061224863877717187737776304314878087593568130978663958692851836324408274101423101230189441 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS004G012082E0AtanH6_exact : hsum (-q11EdgeS004G012082E0AtanDown ^ 2) 6 0 = q11EdgeS004G012082E0AtanH6 := by
  have hBridge1 : q11EdgeS004G012082E0AtanDown = N3.frac (35552746079) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (35552746079 : Int) * (35552746079 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1263997753757849874241 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G012082E0AtanDown * q11EdgeS004G012082E0AtanDown) = N3.frac (1263997753757849874241) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G012082E0AtanDown ^ 2) = (q11EdgeS004G012082E0AtanDown * q11EdgeS004G012082E0AtanDown) := pow_two q11EdgeS004G012082E0AtanDown
  have hBridge8 : (q11EdgeS004G012082E0AtanDown ^ 2) = N3.frac (1263997753757849874241) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G012082E0AtanDown ^ 2)) = N3.frac (-1263997753757849874241) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1263997753757849874241) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G012082E0AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G012082E0AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G012082E0AtanH5_exact : hsum (-q11EdgeS004G012082E0AtanDown ^ 2) 5 1 = q11EdgeS004G012082E0AtanH5 := by
  have hBridge1 : q11EdgeS004G012082E0AtanDown = N3.frac (35552746079) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (35552746079 : Int) * (35552746079 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1263997753757849874241 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G012082E0AtanDown * q11EdgeS004G012082E0AtanDown) = N3.frac (1263997753757849874241) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G012082E0AtanDown ^ 2) = (q11EdgeS004G012082E0AtanDown * q11EdgeS004G012082E0AtanDown) := pow_two q11EdgeS004G012082E0AtanDown
  have hBridge8 : (q11EdgeS004G012082E0AtanDown ^ 2) = N3.frac (1263997753757849874241) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G012082E0AtanDown ^ 2)) = N3.frac (-1263997753757849874241) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1263997753757849874241) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G012082E0AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G012082E0AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-1263997753757849874241 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G012082E0AtanDown ^ 2)) * q11EdgeS004G012082E0AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G012082E0AtanDown ^ 2)) * q11EdgeS004G012082E0AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G012082E0AtanDown ^ 2)) * q11EdgeS004G012082E0AtanH6)) = q11EdgeS004G012082E0AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G012082E0AtanDown ^ 2) 5 0 q11EdgeS004G012082E0AtanH6 q11EdgeS004G012082E0AtanH5 q11EdgeS004G012082E0AtanH6_exact hBridge33
private theorem root158SharedFracBridge_8bedb1b02a6329a6 : q11EdgeS004G012082E0AtanH4 = N3.frac (3313170024156409581573815) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS004G012082E0AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G012082E0AtanH4_exact : hsum (-q11EdgeS004G012082E0AtanDown ^ 2) 4 2 = q11EdgeS004G012082E0AtanH4 := by
  have hBridge1 : q11EdgeS004G012082E0AtanDown = N3.frac (35552746079) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (35552746079 : Int) * (35552746079 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1263997753757849874241 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G012082E0AtanDown * q11EdgeS004G012082E0AtanDown) = N3.frac (1263997753757849874241) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G012082E0AtanDown ^ 2) = (q11EdgeS004G012082E0AtanDown * q11EdgeS004G012082E0AtanDown) := pow_two q11EdgeS004G012082E0AtanDown
  have hBridge8 : (q11EdgeS004G012082E0AtanDown ^ 2) = N3.frac (1263997753757849874241) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G012082E0AtanDown ^ 2)) = N3.frac (-1263997753757849874241) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1263997753757849874241) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G012082E0AtanH4 = N3.frac (3313170024156409581573815) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_8bedb1b02a6329a6
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G012082E0AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-1263997753757849874241 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-1263997753757849874241 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G012082E0AtanDown ^ 2)) * q11EdgeS004G012082E0AtanH5) = N3.frac (-1263997753757849874241) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-1263997753757849874241 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3313170024156409581573815 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G012082E0AtanDown ^ 2)) * q11EdgeS004G012082E0AtanH5)) = N3.frac (3313170024156409581573815) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3313170024156409581573815 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3313170024156409581573815 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G012082E0AtanDown ^ 2)) * q11EdgeS004G012082E0AtanH5)) = q11EdgeS004G012082E0AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G012082E0AtanDown ^ 2) 4 1 q11EdgeS004G012082E0AtanH5 q11EdgeS004G012082E0AtanH4 q11EdgeS004G012082E0AtanH5_exact hBridge33
private theorem root158SharedFracBridge_ee2c98c8710d4225 : q11EdgeS004G012082E0AtanH3 = N3.frac (9013726504706501005960679194351968697220822413759) (((693 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS004G012082E0AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G012082E0AtanH3_exact : hsum (-q11EdgeS004G012082E0AtanDown ^ 2) 3 3 = q11EdgeS004G012082E0AtanH3 := by
  have hBridge1 : q11EdgeS004G012082E0AtanDown = N3.frac (35552746079) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (35552746079 : Int) * (35552746079 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1263997753757849874241 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G012082E0AtanDown * q11EdgeS004G012082E0AtanDown) = N3.frac (1263997753757849874241) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G012082E0AtanDown ^ 2) = (q11EdgeS004G012082E0AtanDown * q11EdgeS004G012082E0AtanDown) := pow_two q11EdgeS004G012082E0AtanDown
  have hBridge8 : (q11EdgeS004G012082E0AtanDown ^ 2) = N3.frac (1263997753757849874241) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G012082E0AtanDown ^ 2)) = N3.frac (-1263997753757849874241) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1263997753757849874241) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G012082E0AtanH3 = N3.frac (9013726504706501005960679194351968697220822413759) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_ee2c98c8710d4225
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G012082E0AtanH4 = N3.frac (3313170024156409581573815) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_8bedb1b02a6329a6
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-1263997753757849874241 : Int) * (3313170024156409581573815 : Int) * (((99 * 2 ^ 156 : Nat) : Int) : Int) = (-4187839468351542917802958297147498128608599415 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G012082E0AtanDown ^ 2)) * q11EdgeS004G012082E0AtanH4) = N3.frac (-4187839468351542917802958297147498128608599415) (((99 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 156 : Nat) : Int) + (-4187839468351542917802958297147498128608599415 : Int) * 7) * (((693 * 2 ^ 156 : Nat) : Int) : Int) = (9013726504706501005960679194351968697220822413759 : Int) * 7 * ((99 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G012082E0AtanDown ^ 2)) * q11EdgeS004G012082E0AtanH4)) = N3.frac (9013726504706501005960679194351968697220822413759) (((693 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (9013726504706501005960679194351968697220822413759 : Int) * ((693 * 2 ^ 156 : Nat) : Int) = (9013726504706501005960679194351968697220822413759 : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G012082E0AtanDown ^ 2)) * q11EdgeS004G012082E0AtanH4)) = q11EdgeS004G012082E0AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G012082E0AtanDown ^ 2) 3 2 q11EdgeS004G012082E0AtanH4 q11EdgeS004G012082E0AtanH3 q11EdgeS004G012082E0AtanH4_exact hBridge33
private theorem root158SharedFracBridge_a7840903659d7500 : q11EdgeS004G012082E0AtanH2 = N3.frac (19074674223028759755298837608281928656978253863103896625130512887281238917) (((3465 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS004G012082E0AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G012082E0AtanH2_exact : hsum (-q11EdgeS004G012082E0AtanDown ^ 2) 2 4 = q11EdgeS004G012082E0AtanH2 := by
  have hBridge1 : q11EdgeS004G012082E0AtanDown = N3.frac (35552746079) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (35552746079 : Int) * (35552746079 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1263997753757849874241 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G012082E0AtanDown * q11EdgeS004G012082E0AtanDown) = N3.frac (1263997753757849874241) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G012082E0AtanDown ^ 2) = (q11EdgeS004G012082E0AtanDown * q11EdgeS004G012082E0AtanDown) := pow_two q11EdgeS004G012082E0AtanDown
  have hBridge8 : (q11EdgeS004G012082E0AtanDown ^ 2) = N3.frac (1263997753757849874241) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G012082E0AtanDown ^ 2)) = N3.frac (-1263997753757849874241) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1263997753757849874241) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G012082E0AtanH2 = N3.frac (19074674223028759755298837608281928656978253863103896625130512887281238917) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_a7840903659d7500
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G012082E0AtanH3 = N3.frac (9013726504706501005960679194351968697220822413759) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_ee2c98c8710d4225
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-1263997753757849874241 : Int) * (9013726504706501005960679194351968697220822413759 : Int) * (((693 * 2 ^ 234 : Nat) : Int) : Int) = (-11393330054936612694061128389997179443244041550482981156000852218081919 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G012082E0AtanDown ^ 2)) * q11EdgeS004G012082E0AtanH3) = N3.frac (-11393330054936612694061128389997179443244041550482981156000852218081919) (((693 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 234 : Nat) : Int) + (-11393330054936612694061128389997179443244041550482981156000852218081919 : Int) * 5) * (((3465 * 2 ^ 234 : Nat) : Int) : Int) = (19074674223028759755298837608281928656978253863103896625130512887281238917 : Int) * 5 * ((693 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G012082E0AtanDown ^ 2)) * q11EdgeS004G012082E0AtanH3)) = N3.frac (19074674223028759755298837608281928656978253863103896625130512887281238917) (((3465 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (19074674223028759755298837608281928656978253863103896625130512887281238917 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) = (19074674223028759755298837608281928656978253863103896625130512887281238917 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G012082E0AtanDown ^ 2)) * q11EdgeS004G012082E0AtanH3)) = q11EdgeS004G012082E0AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G012082E0AtanDown ^ 2) 2 3 q11EdgeS004G012082E0AtanH3 q11EdgeS004G012082E0AtanH2 q11EdgeS004G012082E0AtanH3_exact hBridge33
private theorem root158SharedFracBridge_2d142367831e963d : q11EdgeS004G012082E0AtanH1 = N3.frac (9612862414349722423159479387835099276527434032720713690752569816933122151642392286326263853133883) (((3465 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS004G012082E0AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G012082E0AtanH1_exact : hsum (-q11EdgeS004G012082E0AtanDown ^ 2) 1 5 = q11EdgeS004G012082E0AtanH1 := by
  have hBridge1 : q11EdgeS004G012082E0AtanDown = N3.frac (35552746079) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (35552746079 : Int) * (35552746079 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1263997753757849874241 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G012082E0AtanDown * q11EdgeS004G012082E0AtanDown) = N3.frac (1263997753757849874241) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G012082E0AtanDown ^ 2) = (q11EdgeS004G012082E0AtanDown * q11EdgeS004G012082E0AtanDown) := pow_two q11EdgeS004G012082E0AtanDown
  have hBridge8 : (q11EdgeS004G012082E0AtanDown ^ 2) = N3.frac (1263997753757849874241) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G012082E0AtanDown ^ 2)) = N3.frac (-1263997753757849874241) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1263997753757849874241) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G012082E0AtanH1 = N3.frac (9612862414349722423159479387835099276527434032720713690752569816933122151642392286326263853133883) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_2d142367831e963d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G012082E0AtanH2 = N3.frac (19074674223028759755298837608281928656978253863103896625130512887281238917) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_a7840903659d7500
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-1263997753757849874241 : Int) * (19074674223028759755298837608281928656978253863103896625130512887281238917 : Int) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (-24110345371571112646184950547059678027736761505590798656934312108533251781982070222647125036997 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G012082E0AtanDown ^ 2)) * q11EdgeS004G012082E0AtanH2) = N3.frac (-24110345371571112646184950547059678027736761505590798656934312108533251781982070222647125036997) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) + (-24110345371571112646184950547059678027736761505590798656934312108533251781982070222647125036997 : Int) * 3) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (9612862414349722423159479387835099276527434032720713690752569816933122151642392286326263853133883 : Int) * 3 * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G012082E0AtanDown ^ 2)) * q11EdgeS004G012082E0AtanH2)) = N3.frac (9612862414349722423159479387835099276527434032720713690752569816933122151642392286326263853133883) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (9612862414349722423159479387835099276527434032720713690752569816933122151642392286326263853133883 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) = (9612862414349722423159479387835099276527434032720713690752569816933122151642392286326263853133883 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G012082E0AtanDown ^ 2)) * q11EdgeS004G012082E0AtanH2)) = q11EdgeS004G012082E0AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G012082E0AtanDown ^ 2) 1 4 q11EdgeS004G012082E0AtanH2 q11EdgeS004G012082E0AtanH1 q11EdgeS004G012082E0AtanH2_exact hBridge33
private theorem root158SharedFracBridge_28c963667cfa47d9 : q11EdgeS004G012082E0AtanH0 = N3.frac (8725638257613518399444141662728789747154462516706240676537662143848339570295860577062837076222235794860120026805153508357) (((3465 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS004G012082E0AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G012082E0AtanH0_exact : hsum (-q11EdgeS004G012082E0AtanDown ^ 2) 0 6 = q11EdgeS004G012082E0AtanH0 := by
  have hBridge1 : q11EdgeS004G012082E0AtanDown = N3.frac (35552746079) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (35552746079 : Int) * (35552746079 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1263997753757849874241 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G012082E0AtanDown * q11EdgeS004G012082E0AtanDown) = N3.frac (1263997753757849874241) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G012082E0AtanDown ^ 2) = (q11EdgeS004G012082E0AtanDown * q11EdgeS004G012082E0AtanDown) := pow_two q11EdgeS004G012082E0AtanDown
  have hBridge8 : (q11EdgeS004G012082E0AtanDown ^ 2) = N3.frac (1263997753757849874241) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G012082E0AtanDown ^ 2)) = N3.frac (-1263997753757849874241) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1263997753757849874241) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G012082E0AtanH0 = N3.frac (8725638257613518399444141662728789747154462516706240676537662143848339570295860577062837076222235794860120026805153508357) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_28c963667cfa47d9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G012082E0AtanH1 = N3.frac (9612862414349722423159479387835099276527434032720713690752569816933122151642392286326263853133883) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_2d142367831e963d
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-1263997753757849874241 : Int) * (9612862414349722423159479387835099276527434032720713690752569816933122151642392286326263853133883 : Int) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (-12150636498921310670858269879058050260020463912176776546551401477191689751360848124390608461043097645157796325286007803 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G012082E0AtanDown ^ 2)) * q11EdgeS004G012082E0AtanH1) = N3.frac (-12150636498921310670858269879058050260020463912176776546551401477191689751360848124390608461043097645157796325286007803) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) + (-12150636498921310670858269879058050260020463912176776546551401477191689751360848124390608461043097645157796325286007803 : Int) * 1) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (8725638257613518399444141662728789747154462516706240676537662143848339570295860577062837076222235794860120026805153508357 : Int) * 1 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G012082E0AtanDown ^ 2)) * q11EdgeS004G012082E0AtanH1)) = N3.frac (8725638257613518399444141662728789747154462516706240676537662143848339570295860577062837076222235794860120026805153508357) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8725638257613518399444141662728789747154462516706240676537662143848339570295860577062837076222235794860120026805153508357 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) = (8725638257613518399444141662728789747154462516706240676537662143848339570295860577062837076222235794860120026805153508357 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G012082E0AtanDown ^ 2)) * q11EdgeS004G012082E0AtanH1)) = q11EdgeS004G012082E0AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G012082E0AtanDown ^ 2) 0 5 q11EdgeS004G012082E0AtanH1 q11EdgeS004G012082E0AtanH0 q11EdgeS004G012082E0AtanH1_exact hBridge33
theorem q11EdgeS004G012082E0AtanP0_exact : (q11EdgeS004G012082E0AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G012082E0AtanP0 := by
  have hBridge1 : q11EdgeS004G012082E0AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G012082E0AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_2c53af0bd88bdd93 : q11EdgeS004G012082E0AtanP1 = N3.frac (1263997753757849874241) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS004G012082E0AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G012082E0AtanP1_exact : (q11EdgeS004G012082E0AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G012082E0AtanP1 := by
  have hBridge1 : q11EdgeS004G012082E0AtanP1 = N3.frac (1263997753757849874241) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_2c53af0bd88bdd93
  have hBridge2 : q11EdgeS004G012082E0AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G012082E0AtanDown = N3.frac (35552746079) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (35552746079 : Int) * (35552746079 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1263997753757849874241 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G012082E0AtanDown * q11EdgeS004G012082E0AtanDown) = N3.frac (1263997753757849874241) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G012082E0AtanDown ^ 2) = (q11EdgeS004G012082E0AtanDown * q11EdgeS004G012082E0AtanDown) := pow_two q11EdgeS004G012082E0AtanDown
  have hBridge10 : (q11EdgeS004G012082E0AtanDown ^ 2) = N3.frac (1263997753757849874241) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (1263997753757849874241 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1263997753757849874241 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G012082E0AtanP0 * (q11EdgeS004G012082E0AtanDown ^ 2)) = N3.frac (1263997753757849874241) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1263997753757849874241 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (1263997753757849874241 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G012082E0AtanP0 * (q11EdgeS004G012082E0AtanDown ^ 2)) = q11EdgeS004G012082E0AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G012082E0AtanDown ^ 2) 0 q11EdgeS004G012082E0AtanP0 q11EdgeS004G012082E0AtanP1 q11EdgeS004G012082E0AtanP0_exact hBridge19
private theorem root158SharedFracBridge_888c1bcc9e3f45fb : q11EdgeS004G012082E0AtanP2 = N3.frac (1597690321504890085878249592833099515326081) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS004G012082E0AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G012082E0AtanP2_exact : (q11EdgeS004G012082E0AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G012082E0AtanP2 := by
  have hBridge1 : q11EdgeS004G012082E0AtanP2 = N3.frac (1597690321504890085878249592833099515326081) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_888c1bcc9e3f45fb
  have hBridge2 : q11EdgeS004G012082E0AtanP1 = N3.frac (1263997753757849874241) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_2c53af0bd88bdd93
  have hBridge3 : q11EdgeS004G012082E0AtanDown = N3.frac (35552746079) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (35552746079 : Int) * (35552746079 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1263997753757849874241 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G012082E0AtanDown * q11EdgeS004G012082E0AtanDown) = N3.frac (1263997753757849874241) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G012082E0AtanDown ^ 2) = (q11EdgeS004G012082E0AtanDown * q11EdgeS004G012082E0AtanDown) := pow_two q11EdgeS004G012082E0AtanDown
  have hBridge10 : (q11EdgeS004G012082E0AtanDown ^ 2) = N3.frac (1263997753757849874241) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1263997753757849874241 : Int) * (1263997753757849874241 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (1597690321504890085878249592833099515326081 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G012082E0AtanP1 * (q11EdgeS004G012082E0AtanDown ^ 2)) = N3.frac (1597690321504890085878249592833099515326081) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1597690321504890085878249592833099515326081 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (1597690321504890085878249592833099515326081 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G012082E0AtanP1 * (q11EdgeS004G012082E0AtanDown ^ 2)) = q11EdgeS004G012082E0AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G012082E0AtanDown ^ 2) 1 q11EdgeS004G012082E0AtanP1 q11EdgeS004G012082E0AtanP2 q11EdgeS004G012082E0AtanP1_exact hBridge19
private theorem root158SharedFracBridge_88f7831dc5b1f8af : q11EdgeS004G012082E0AtanP3 = N3.frac (2019476977582838056290628326363561835363329368888101537957379521) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS004G012082E0AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G012082E0AtanP3_exact : (q11EdgeS004G012082E0AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G012082E0AtanP3 := by
  have hBridge1 : q11EdgeS004G012082E0AtanP3 = N3.frac (2019476977582838056290628326363561835363329368888101537957379521) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_88f7831dc5b1f8af
  have hBridge2 : q11EdgeS004G012082E0AtanP2 = N3.frac (1597690321504890085878249592833099515326081) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_888c1bcc9e3f45fb
  have hBridge3 : q11EdgeS004G012082E0AtanDown = N3.frac (35552746079) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (35552746079 : Int) * (35552746079 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1263997753757849874241 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G012082E0AtanDown * q11EdgeS004G012082E0AtanDown) = N3.frac (1263997753757849874241) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G012082E0AtanDown ^ 2) = (q11EdgeS004G012082E0AtanDown * q11EdgeS004G012082E0AtanDown) := pow_two q11EdgeS004G012082E0AtanDown
  have hBridge10 : (q11EdgeS004G012082E0AtanDown ^ 2) = N3.frac (1263997753757849874241) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1597690321504890085878249592833099515326081 : Int) * (1263997753757849874241 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (2019476977582838056290628326363561835363329368888101537957379521 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G012082E0AtanP2 * (q11EdgeS004G012082E0AtanDown ^ 2)) = N3.frac (2019476977582838056290628326363561835363329368888101537957379521) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2019476977582838056290628326363561835363329368888101537957379521 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (2019476977582838056290628326363561835363329368888101537957379521 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G012082E0AtanP2 * (q11EdgeS004G012082E0AtanDown ^ 2)) = q11EdgeS004G012082E0AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G012082E0AtanDown ^ 2) 2 q11EdgeS004G012082E0AtanP2 q11EdgeS004G012082E0AtanP3 q11EdgeS004G012082E0AtanP2_exact hBridge19
private theorem root158SharedFracBridge_816969d987239557 : q11EdgeS004G012082E0AtanP4 = N3.frac (2552614363430399048007990316601414377057301902648394761168881572854455071007758818561) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS004G012082E0AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G012082E0AtanP4_exact : (q11EdgeS004G012082E0AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G012082E0AtanP4 := by
  have hBridge1 : q11EdgeS004G012082E0AtanP4 = N3.frac (2552614363430399048007990316601414377057301902648394761168881572854455071007758818561) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_816969d987239557
  have hBridge2 : q11EdgeS004G012082E0AtanP3 = N3.frac (2019476977582838056290628326363561835363329368888101537957379521) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_88f7831dc5b1f8af
  have hBridge3 : q11EdgeS004G012082E0AtanDown = N3.frac (35552746079) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (35552746079 : Int) * (35552746079 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1263997753757849874241 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G012082E0AtanDown * q11EdgeS004G012082E0AtanDown) = N3.frac (1263997753757849874241) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G012082E0AtanDown ^ 2) = (q11EdgeS004G012082E0AtanDown * q11EdgeS004G012082E0AtanDown) := pow_two q11EdgeS004G012082E0AtanDown
  have hBridge10 : (q11EdgeS004G012082E0AtanDown ^ 2) = N3.frac (1263997753757849874241) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2019476977582838056290628326363561835363329368888101537957379521 : Int) * (1263997753757849874241 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (2552614363430399048007990316601414377057301902648394761168881572854455071007758818561 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G012082E0AtanP3 * (q11EdgeS004G012082E0AtanDown ^ 2)) = N3.frac (2552614363430399048007990316601414377057301902648394761168881572854455071007758818561) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2552614363430399048007990316601414377057301902648394761168881572854455071007758818561 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (2552614363430399048007990316601414377057301902648394761168881572854455071007758818561 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G012082E0AtanP3 * (q11EdgeS004G012082E0AtanDown ^ 2)) = q11EdgeS004G012082E0AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G012082E0AtanDown ^ 2) 3 q11EdgeS004G012082E0AtanP3 q11EdgeS004G012082E0AtanP4 q11EdgeS004G012082E0AtanP3_exact hBridge19
private theorem root158SharedFracBridge_0fa800ade960c326 : q11EdgeS004G012082E0AtanP5 = N3.frac (3226498821586048242886937074119247952221852017365801329747293956203497135943633647186853439214712586587201) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS004G012082E0AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G012082E0AtanP5_exact : (q11EdgeS004G012082E0AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G012082E0AtanP5 := by
  have hBridge1 : q11EdgeS004G012082E0AtanP5 = N3.frac (3226498821586048242886937074119247952221852017365801329747293956203497135943633647186853439214712586587201) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_0fa800ade960c326
  have hBridge2 : q11EdgeS004G012082E0AtanP4 = N3.frac (2552614363430399048007990316601414377057301902648394761168881572854455071007758818561) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_816969d987239557
  have hBridge3 : q11EdgeS004G012082E0AtanDown = N3.frac (35552746079) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (35552746079 : Int) * (35552746079 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1263997753757849874241 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G012082E0AtanDown * q11EdgeS004G012082E0AtanDown) = N3.frac (1263997753757849874241) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G012082E0AtanDown ^ 2) = (q11EdgeS004G012082E0AtanDown * q11EdgeS004G012082E0AtanDown) := pow_two q11EdgeS004G012082E0AtanDown
  have hBridge10 : (q11EdgeS004G012082E0AtanDown ^ 2) = N3.frac (1263997753757849874241) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2552614363430399048007990316601414377057301902648394761168881572854455071007758818561 : Int) * (1263997753757849874241 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (3226498821586048242886937074119247952221852017365801329747293956203497135943633647186853439214712586587201 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G012082E0AtanP4 * (q11EdgeS004G012082E0AtanDown ^ 2)) = N3.frac (3226498821586048242886937074119247952221852017365801329747293956203497135943633647186853439214712586587201) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3226498821586048242886937074119247952221852017365801329747293956203497135943633647186853439214712586587201 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (3226498821586048242886937074119247952221852017365801329747293956203497135943633647186853439214712586587201 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G012082E0AtanP4 * (q11EdgeS004G012082E0AtanDown ^ 2)) = q11EdgeS004G012082E0AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G012082E0AtanDown ^ 2) 4 q11EdgeS004G012082E0AtanP4 q11EdgeS004G012082E0AtanP5 q11EdgeS004G012082E0AtanP4_exact hBridge19
private theorem root158SharedFracBridge_43db645ced405cd6 : q11EdgeS004G012082E0AtanP6 = N3.frac (4078287262987114601336408051771148150061224863877717187737776304314878087593568130978663958692851836324408274101423101230189441) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS004G012082E0AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G012082E0AtanP6_exact : (q11EdgeS004G012082E0AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G012082E0AtanP6 := by
  have hBridge1 : q11EdgeS004G012082E0AtanP6 = N3.frac (4078287262987114601336408051771148150061224863877717187737776304314878087593568130978663958692851836324408274101423101230189441) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_43db645ced405cd6
  have hBridge2 : q11EdgeS004G012082E0AtanP5 = N3.frac (3226498821586048242886937074119247952221852017365801329747293956203497135943633647186853439214712586587201) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_0fa800ade960c326
  have hBridge3 : q11EdgeS004G012082E0AtanDown = N3.frac (35552746079) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (35552746079 : Int) * (35552746079 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1263997753757849874241 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G012082E0AtanDown * q11EdgeS004G012082E0AtanDown) = N3.frac (1263997753757849874241) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G012082E0AtanDown ^ 2) = (q11EdgeS004G012082E0AtanDown * q11EdgeS004G012082E0AtanDown) := pow_two q11EdgeS004G012082E0AtanDown
  have hBridge10 : (q11EdgeS004G012082E0AtanDown ^ 2) = N3.frac (1263997753757849874241) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3226498821586048242886937074119247952221852017365801329747293956203497135943633647186853439214712586587201 : Int) * (1263997753757849874241 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (4078287262987114601336408051771148150061224863877717187737776304314878087593568130978663958692851836324408274101423101230189441 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G012082E0AtanP5 * (q11EdgeS004G012082E0AtanDown ^ 2)) = N3.frac (4078287262987114601336408051771148150061224863877717187737776304314878087593568130978663958692851836324408274101423101230189441) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4078287262987114601336408051771148150061224863877717187737776304314878087593568130978663958692851836324408274101423101230189441 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (4078287262987114601336408051771148150061224863877717187737776304314878087593568130978663958692851836324408274101423101230189441 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G012082E0AtanP5 * (q11EdgeS004G012082E0AtanDown ^ 2)) = q11EdgeS004G012082E0AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G012082E0AtanDown ^ 2) 5 q11EdgeS004G012082E0AtanP5 q11EdgeS004G012082E0AtanP6 q11EdgeS004G012082E0AtanP5_exact hBridge19
def q11EdgeS004G012082E0AtanSeries : QI := ⟨((1218858722131045977521316050214506246722265922532240968215758545520713794438765927311937347995842032495073098813675960803697700257740085546386608467903981481 : Rat) / (45045 * 2 ^ 507)), ((1218858722148212407557600771571913934316784438642988512881276166410838159214310790696880589220497088697733428086689339222348580364639144156490722576626407511 : Rat) / (45045 * 2 ^ 507))⟩
def q11EdgeS004G012082E0AtanShifted : QI := ⟨((557182717660812944960480165251679090790297910450371064554978969594979122650276424654964734032538747739481821125954299790821445528347286548653272791585971179325503084158297 : Rat) / (4295825958251953125 * 2 ^ 507)), ((557182717662450063307078970738374781469029162487754043074541392631259839284718489651872079806290148584607768697524828653290114744755987503104673842814154387571955318661799 : Rat) / (4295825958251953125 * 2 ^ 507))⟩
def q11EdgeS004G012082E0AtanPositive : QI := ⟨((2270133319747278565840011926217850616105364491556670585573869535917643621919468723801326888418793756626168211038541222910458568783043340549520298322544115161193293672078681 : Rat) / (4295825958251953125 * 2 ^ 507)), ((2270133319748915684195610358165281274468101122615879687372948477567450330585299635213999025870953883382226586668511431506744479862643322228984528433898604981383543729169063 : Rat) / (4295825958251953125 * 2 ^ 507))⟩
def q11EdgeS004G012082E0AtanValue : QI := ⟨((346686330893 : Rat) / 274877906944), ((693372661787 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_e60b9d110d6da8c5 : q11EdgeS004G012082E0AtanSeries.lo = N3.frac (1218858722131045977521316050214506246722265922532240968215758545520713794438765927311937347995842032495073098813675960803697700257740085546386608467903981481) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G012082E0AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_63ff6707a507b54d : q11EdgeS004G012082E0AtanSeries.hi = N3.frac (1218858722148212407557600771571913934316784438642988512881276166410838159214310790696880589220497088697733428086689339222348580364639144156490722576626407511) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G012082E0AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G012082E0AtanSeries_exact : atser q11EdgeS004G012082E0AtanRatio = q11EdgeS004G012082E0AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G012082E0AtanRatio q11EdgeS004G012082E0AtanDown q11EdgeS004G012082E0AtanUp q11EdgeS004G012082E0AtanH0 q11EdgeS004G012082E0AtanP6 q11EdgeS004G012082E0AtanSeries
    q11EdgeS004G012082E0AtanDown_exact q11EdgeS004G012082E0AtanUp_exact q11EdgeS004G012082E0AtanH0_exact q11EdgeS004G012082E0AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G012082E0AtanDown = N3.frac (35552746079) (549755813888) := rfl
  have hBridge5 : q11EdgeS004G012082E0AtanUp = N3.frac (71105492159) (1099511627776) := rfl
  have hBridge6 : q11EdgeS004G012082E0AtanH0 = N3.frac (8725638257613518399444141662728789747154462516706240676537662143848339570295860577062837076222235794860120026805153508357) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_28c963667cfa47d9
  have hBridge7 : q11EdgeS004G012082E0AtanP6 = N3.frac (4078287262987114601336408051771148150061224863877717187737776304314878087593568130978663958692851836324408274101423101230189441) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_43db645ced405cd6
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt10 : (0 : Int) * 549755813888 ≤ (35552746079 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 35552746079 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS004G012082E0AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (35552746079 : Int) * (8725638257613518399444141662728789747154462516706240676537662143848339570295860577062837076222235794860120026805153508357 : Int) * (((3465 * 2 ^ 429 : Nat) : Int) : Int) = (310220401350141408173232063279101520123561218648180270207604675080530788628496702001101458198275917788326580636466296291232425482203 : Int) * 549755813888 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G012082E0AtanDown * q11EdgeS004G012082E0AtanH0) = N3.frac (310220401350141408173232063279101520123561218648180270207604675080530788628496702001101458198275917788326580636466296291232425482203) (((3465 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (35552746079 : Int) * (4078287262987114601336408051771148150061224863877717187737776304314878087593568130978663958692851836324408274101423101230189441 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (144994311498200780470186629522550716397417315889165818481815133383409892710055247914271053490075906089210556039054527410581637724939951839 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS004G012082E0AtanDown * q11EdgeS004G012082E0AtanP6) = N3.frac (144994311498200780470186629522550716397417315889165818481815133383409892710055247914271053490075906089210556039054527410581637724939951839) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (144994311498200780470186629522550716397417315889165818481815133383409892710055247914271053490075906089210556039054527410581637724939951839 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (144994311498200780470186629522550716397417315889165818481815133383409892710055247914271053490075906089210556039054527410581637724939951839 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS004G012082E0AtanDown * q11EdgeS004G012082E0AtanP6) / (13 : Rat)) = N3.frac (144994311498200780470186629522550716397417315889165818481815133383409892710055247914271053490075906089210556039054527410581637724939951839) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((310220401350141408173232063279101520123561218648180270207604675080530788628496702001101458198275917788326580636466296291232425482203 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (144994311498200780470186629522550716397417315889165818481815133383409892710055247914271053490075906089210556039054527410581637724939951839 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (1218858722131045977521316050214506246722265922532240968215758545520713794438765927311937347995842032495073098813675960803697700257740085546386608467903981481 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS004G012082E0AtanDown * q11EdgeS004G012082E0AtanH0) - ((q11EdgeS004G012082E0AtanDown * q11EdgeS004G012082E0AtanP6) / (13 : Rat))) = N3.frac (1218858722131045977521316050214506246722265922532240968215758545520713794438765927311937347995842032495073098813675960803697700257740085546386608467903981481) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((310220401350141408173232063279101520123561218648180270207604675080530788628496702001101458198275917788326580636466296291232425482203 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (144994311498200780470186629522550716397417315889165818481815133383409892710055247914271053490075906089210556039054527410581637724939951839 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (1218858722131046982331894732745914905115608513808705602317757657439835873417640274342493828678710078393473785039705159032851050905615040877136042301770225751 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS004G012082E0AtanDown * q11EdgeS004G012082E0AtanH0) + ((q11EdgeS004G012082E0AtanDown * q11EdgeS004G012082E0AtanP6) / (13 : Rat))) = N3.frac (1218858722131046982331894732745914905115608513808705602317757657439835873417640274342493828678710078393473785039705159032851050905615040877136042301770225751) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((71105492159 : Int) * 549755813888 - (35552746079 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge43 : (q11EdgeS004G012082E0AtanUp - q11EdgeS004G012082E0AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((1218858722131046982331894732745914905115608513808705602317757657439835873417640274342493828678710078393473785039705159032851050905615040877136042301770225751 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 507 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (1218858722148212407557600771571913934316784438642988512881276166410838159214310790696880589220497088697733428086689339222348580364639144156490722576626407511 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS004G012082E0AtanDown * q11EdgeS004G012082E0AtanH0) + ((q11EdgeS004G012082E0AtanDown * q11EdgeS004G012082E0AtanP6) / (13 : Rat))) + (q11EdgeS004G012082E0AtanUp - q11EdgeS004G012082E0AtanDown)) = N3.frac (1218858722148212407557600771571913934316784438642988512881276166410838159214310790696880589220497088697733428086689339222348580364639144156490722576626407511) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS004G012082E0AtanSeries.lo = N3.frac (1218858722131045977521316050214506246722265922532240968215758545520713794438765927311937347995842032495073098813675960803697700257740085546386608467903981481) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_e60b9d110d6da8c5
  have hBridge52 : q11EdgeS004G012082E0AtanSeries.hi = N3.frac (1218858722148212407557600771571913934316784438642988512881276166410838159214310790696880589220497088697733428086689339222348580364639144156490722576626407511) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_63ff6707a507b54d
  have hInt53 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (1218858722131045977521316050214506246722265922532240968215758545520713794438765927311937347995842032495073098813675960803697700257740085546386608467903981481 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (1218858722131045977521316050214506246722265922532240968215758545520713794438765927311937347995842032495073098813675960803697700257740085546386608467903981481 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS004G012082E0AtanDown * q11EdgeS004G012082E0AtanH0) - ((q11EdgeS004G012082E0AtanDown * q11EdgeS004G012082E0AtanP6) / (13 : Rat))) = q11EdgeS004G012082E0AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (1218858722148212407557600771571913934316784438642988512881276166410838159214310790696880589220497088697733428086689339222348580364639144156490722576626407511 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (1218858722148212407557600771571913934316784438642988512881276166410838159214310790696880589220497088697733428086689339222348580364639144156490722576626407511 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS004G012082E0AtanDown * q11EdgeS004G012082E0AtanH0) + ((q11EdgeS004G012082E0AtanDown * q11EdgeS004G012082E0AtanP6) / (13 : Rat))) + (q11EdgeS004G012082E0AtanUp - q11EdgeS004G012082E0AtanDown)) = q11EdgeS004G012082E0AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_566aca907d061006 : q11EdgeS004G012082E0AtanShifted.lo = N3.frac (557182717660812944960480165251679090790297910450371064554978969594979122650276424654964734032538747739481821125954299790821445528347286548653272791585971179325503084158297) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G012082E0AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_2ca0de5c5b69cf5b : q11EdgeS004G012082E0AtanShifted.hi = N3.frac (557182717662450063307078970738374781469029162487754043074541392631259839284718489651872079806290148584607768697524828653290114744755987503104673842814154387571955318661799) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G012082E0AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G012082E0AtanShifted_exact : atanS q11EdgeS004G012082E0AtanReduced = q11EdgeS004G012082E0AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G012082E0AtanReduced q11EdgeS004G012082E0AtanRatio q11EdgeS004G012082E0AtanIndex q11EdgeS004G012082E0AtanSeries q11EdgeS004G012082E0AtanShifted
    q11EdgeS004G012082E0AtanIndex_exact q11EdgeS004G012082E0AtanRatio_exact q11EdgeS004G012082E0AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS004G012082E0AtanSeries.lo = N3.frac (1218858722131045977521316050214506246722265922532240968215758545520713794438765927311937347995842032495073098813675960803697700257740085546386608467903981481) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_e60b9d110d6da8c5
  have hBridge9 : q11EdgeS004G012082E0AtanSeries.hi = N3.frac (1218858722148212407557600771571913934316784438642988512881276166410838159214310790696880589220497088697733428086689339222348580364639144156490722576626407511) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_63ff6707a507b54d
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((244978663126864154172 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (1218858722131045977521316050214506246722265922532240968215758545520713794438765927311937347995842032495073098813675960803697700257740085546386608467903981481 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) = (557182717660812944960480165251679090790297910450371064554978969594979122650276424654964734032538747739481821125954299790821445528347286548653272791585971179325503084158297 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS004G012082E0AtanSeries.lo) = N3.frac (557182717660812944960480165251679090790297910450371064554978969594979122650276424654964734032538747739481821125954299790821445528347286548653272791585971179325503084158297) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((244978663126864154174 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (1218858722148212407557600771571913934316784438642988512881276166410838159214310790696880589220497088697733428086689339222348580364639144156490722576626407511 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) = (557182717662450063307078970738374781469029162487754043074541392631259839284718489651872079806290148584607768697524828653290114744755987503104673842814154387571955318661799 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS004G012082E0AtanSeries.hi) = N3.frac (557182717662450063307078970738374781469029162487754043074541392631259839284718489651872079806290148584607768697524828653290114744755987503104673842814154387571955318661799) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS004G012082E0AtanShifted.lo = N3.frac (557182717660812944960480165251679090790297910450371064554978969594979122650276424654964734032538747739481821125954299790821445528347286548653272791585971179325503084158297) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_566aca907d061006
  have hBridge21 : q11EdgeS004G012082E0AtanShifted.hi = N3.frac (557182717662450063307078970738374781469029162487754043074541392631259839284718489651872079806290148584607768697524828653290114744755987503104673842814154387571955318661799) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_2ca0de5c5b69cf5b
  have hInt22 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (557182717660812944960480165251679090790297910450371064554978969594979122650276424654964734032538747739481821125954299790821445528347286548653272791585971179325503084158297 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (557182717660812944960480165251679090790297910450371064554978969594979122650276424654964734032538747739481821125954299790821445528347286548653272791585971179325503084158297 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS004G012082E0AtanSeries.lo) = q11EdgeS004G012082E0AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt27 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt28 : (557182717662450063307078970738374781469029162487754043074541392631259839284718489651872079806290148584607768697524828653290114744755987503104673842814154387571955318661799 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (557182717662450063307078970738374781469029162487754043074541392631259839284718489651872079806290148584607768697524828653290114744755987503104673842814154387571955318661799 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS004G012082E0AtanSeries.hi) = q11EdgeS004G012082E0AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS004G012082E0AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_0a2e23321d15340d : q11EdgeS004G012082E0AtanPositive.lo = N3.frac (2270133319747278565840011926217850616105364491556670585573869535917643621919468723801326888418793756626168211038541222910458568783043340549520298322544115161193293672078681) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G012082E0AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_5b441cc7fba4b0d9 : q11EdgeS004G012082E0AtanPositive.hi = N3.frac (2270133319748915684195610358165281274468101122615879687372948477567450330585299635213999025870953883382226586668511431506744479862643322228984528433898604981383543729169063) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G012082E0AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G012082E0AtanPositive_exact : atanP q11EdgeS004G012082E0AtanMagnitude = q11EdgeS004G012082E0AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G012082E0AtanMagnitude q11EdgeS004G012082E0AtanReduced q11EdgeS004G012082E0AtanShifted q11EdgeS004G012082E0AtanPositive
    q11EdgeS004G012082E0AtanReduced_exact q11EdgeS004G012082E0AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G012082E0AtanMagnitude = N3.frac (11948340987438316809121) (3821570583350000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (3821570583350000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3821570583349999999999 rfl
  have hInt7 : (1 : Int) * 3821570583350000000000 < (11948340987438316809121 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8126770404088316809120 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS004G012082E0AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS004G012082E0AtanShifted.lo = N3.frac (557182717660812944960480165251679090790297910450371064554978969594979122650276424654964734032538747739481821125954299790821445528347286548653272791585971179325503084158297) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_566aca907d061006
  have hBridge24 : q11EdgeS004G012082E0AtanShifted.hi = N3.frac (557182717662450063307078970738374781469029162487754043074541392631259839284718489651872079806290148584607768697524828653290114744755987503104673842814154387571955318661799) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_2ca0de5c5b69cf5b
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt32 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt33 : ((157079632679489661923 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) - (557182717662450063307078970738374781469029162487754043074541392631259839284718489651872079806290148584607768697524828653290114744755987503104673842814154387571955318661799 : Int) * 100000000000000000000) * (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) = (2270133319747278565840011926217850616105364491556670585573869535917643621919468723801326888418793756626168211038541222910458568783043340549520298322544115161193293672078681 : Int) * 100000000000000000000 * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G012082E0AtanShifted.hi) = N3.frac (2270133319747278565840011926217850616105364491556670585573869535917643621919468723801326888418793756626168211038541222910458568783043340549520298322544115161193293672078681) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) - (557182717660812944960480165251679090790297910450371064554978969594979122650276424654964734032538747739481821125954299790821445528347286548653272791585971179325503084158297 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) = (2270133319748915684195610358165281274468101122615879687372948477567450330585299635213999025870953883382226586668511431506744479862643322228984528433898604981383543729169063 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G012082E0AtanShifted.lo) = N3.frac (2270133319748915684195610358165281274468101122615879687372948477567450330585299635213999025870953883382226586668511431506744479862643322228984528433898604981383543729169063) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS004G012082E0AtanPositive.lo = N3.frac (2270133319747278565840011926217850616105364491556670585573869535917643621919468723801326888418793756626168211038541222910458568783043340549520298322544115161193293672078681) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_0a2e23321d15340d
  have hBridge46 : q11EdgeS004G012082E0AtanPositive.hi = N3.frac (2270133319748915684195610358165281274468101122615879687372948477567450330585299635213999025870953883382226586668511431506744479862643322228984528433898604981383543729169063) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_5b441cc7fba4b0d9
  have hInt47 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt48 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt49 : (2270133319747278565840011926217850616105364491556670585573869535917643621919468723801326888418793756626168211038541222910458568783043340549520298322544115161193293672078681 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (2270133319747278565840011926217850616105364491556670585573869535917643621919468723801326888418793756626168211038541222910458568783043340549520298322544115161193293672078681 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G012082E0AtanShifted.hi) = q11EdgeS004G012082E0AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (2270133319748915684195610358165281274468101122615879687372948477567450330585299635213999025870953883382226586668511431506744479862643322228984528433898604981383543729169063 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (2270133319748915684195610358165281274468101122615879687372948477567450330585299635213999025870953883382226586668511431506744479862643322228984528433898604981383543729169063 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G012082E0AtanShifted.lo) = q11EdgeS004G012082E0AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS004G012082E0AtanValue_exact : atanI q11EdgeS004G012082E0AtanArgument = q11EdgeS004G012082E0AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G012082E0AtanArgument q11EdgeS004G012082E0AtanMagnitude q11EdgeS004G012082E0AtanPositive q11EdgeS004G012082E0AtanValue
    q11EdgeS004G012082E0AtanMagnitude_exact q11EdgeS004G012082E0AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G012082E0AtanArgument = N3.frac (11948340987438316809121) (3821570583350000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (3821570583350000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3821570583349999999999 rfl
  have hInt7 : (0 : Int) * 3821570583350000000000 ≤ (11948340987438316809121 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 11948340987438316809121 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS004G012082E0AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G012082E0AtanPositive.lo = N3.frac (2270133319747278565840011926217850616105364491556670585573869535917643621919468723801326888418793756626168211038541222910458568783043340549520298322544115161193293672078681) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_0a2e23321d15340d
  have hBridge10 : q11EdgeS004G012082E0AtanPositive.hi = N3.frac (2270133319748915684195610358165281274468101122615879687372948477567450330585299635213999025870953883382226586668511431506744479862643322228984528433898604981383543729169063) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_5b441cc7fba4b0d9
  have hInt11 : 0 < ((4295825958251953125 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt12 : (1386745323572 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) ≤ (2270133319747278565840011926217850616105364491556670585573869535917643621919468723801326888418793756626168211038541222910458568783043340549520298322544115161193293672078681 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 55758094665745664888506586914512750652956615220515851554341030923054207068201499409929143751815979817002367355487490055301600902779272215211202066166951962030907857043456 rfl
  have hInt13 : (2270133319747278565840011926217850616105364491556670585573869535917643621919468723801326888418793756626168211038541222910458568783043340549520298322544115161193293672078681 : Int) * 1099511627776 < ((1386745323572 : Int)+1) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1744167197481247871912569217450711905250347107484682554723428252229904128613543682776556467928119966946446005282768654947264211122482050173548362451209048037969092142956543 rfl
  have hBridge14 : (rdn q11EdgeS004G012082E0AtanPositive.lo) = N3.frac (1386745323572) 1099511627776 := root129_rdn_cert (1386745323572 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((1386745323574 : Int)-1) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) < (2270133319748915684195610358165281274468101122615879687372948477567450330585299635213999025870953883382226586668511431506744479862643322228984528433898604981383543729169063 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 55863470544752441200075619849188372643011446775494676178868948702846510311253841049237829028115091640547498805821464078905152205011871128460479912194342237953751030693887 rfl
  have hInt17 : (2270133319748915684195610358165281274468101122615879687372948477567450330585299635213999025870953883382226586668511431506744479862643322228984528433898604981383543729169063 : Int) * 1099511627776 ≤ (1386745323574 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1744061821602241095601000184516036283260292275929703730098900334450111825370491341137247782651820855122900873832434680923660659820249451260299084605181657762046248969306112 rfl
  have hBridge18 : (rup q11EdgeS004G012082E0AtanPositive.hi) = N3.frac (1386745323574) 1099511627776 := root129_rup_cert (1386745323574 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS004G012082E0AtanValue.lo = N3.frac (346686330893) (274877906944) := rfl
  have hBridge20 : q11EdgeS004G012082E0AtanValue.hi = N3.frac (693372661787) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1386745323572 : Int) * 274877906944 = (346686330893 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS004G012082E0AtanPositive.lo) = q11EdgeS004G012082E0AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1386745323574 : Int) * 549755813888 = (693372661787 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS004G012082E0AtanPositive.hi) = q11EdgeS004G012082E0AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS004G012082E0 : EV := ⟨⟨((257252409883 : Rat) / 549755813888), ((8039137809 : Rat) / 17179869184)⟩, ⟨((1790523024035 : Rat) / 2199023255552), ((895261512021 : Rat) / 1099511627776)⟩, ⟨((346686330893 : Rat) / 274877906944), ((693372661787 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS004G012082E0AtU_exact : edge q11EdgeS004G012082E0U q11EdgeS004G012082Y = q11EdgeS004G012082E0 := by
  refine q11Edge082_exact q11EdgeS004G012082E0U q11EdgeS004G012082Y q11EdgeS004G012082E0LogArgument q11EdgeS004G012082E0AtanArgument q11EdgeS004G012082E0LogValue q11EdgeS004G012082E0AtanValue q11EdgeS004G012082E0
    q11EdgeS004G012082E0LogArgument_exact q11EdgeS004G012082E0AtanArgument_exact q11EdgeS004G012082E0LogValue_exact q11EdgeS004G012082E0AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G012082E0U = N3.frac (11948340987438316809121) (5556984104937970645000) := rfl
  have hBridge5 : q11EdgeS004G012082Y = N3.frac (764314116670000000) (1111396820987594129) := rfl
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
  have hInt17 : 0 < (5556984104937970645000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5556984104937970644999 rfl
  have hInt18 : (0 : Int) * 5556984104937970645000 ≤ (11948340987438316809121 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 11948340987438316809121 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS004G012082E0U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1111396820987594129 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1111396820987594128 rfl
  have hInt22 : (0 : Int) * 1111396820987594129 ≤ (764314116670000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 764314116670000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G012082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G012082E0LogValue.lo = N3.frac (1790523024035) (1099511627776) := rfl
  have hBridge25 : q11EdgeS004G012082E0LogValue.hi = N3.frac (895261512021) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1790523024035 : Int) * (2199023255552 : Int) = (1790523024035 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G012082E0LogValue.lo) = N3.frac (1790523024035) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (895261512021 : Int) * (1099511627776 : Int) = (895261512021 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G012082E0LogValue.hi) = N3.frac (895261512021) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G012082E0AtanValue.lo = N3.frac (346686330893) (274877906944) := rfl
  have hBridge37 : q11EdgeS004G012082E0AtanValue.hi = N3.frac (693372661787) (549755813888) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1790523024035 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-408500231517 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G012082E0LogValue.lo) - (1 : Rat)) = N3.frac (-408500231517) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5556984104937970645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (12219937277491413006788109271040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (11948340987438316809121 : Int) * (-408500231517 : Int) * (12219937277491413006788109271040000 : Int) = (-4880900059612612805282721197266557 : Int) * 5556984104937970645000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS004G012082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G012082E0LogValue.lo) - (1 : Rat))) = N3.frac (-4880900059612612805282721197266557) (12219937277491413006788109271040000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1111396820987594129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (2386706499510041602888302592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (764314116670000000 : Int) * (346686330893 : Int) * (2386706499510041602888302592 : Int) = (2070134818422239275674296875 : Int) * 1111396820987594129 * 274877906944 := rfl
  have hBridge52 : (q11EdgeS004G012082Y * q11EdgeS004G012082E0AtanValue.lo) = N3.frac (2070134818422239275674296875) (2386706499510041602888302592) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (12219937277491413006788109271040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2386706499510041602888302592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (12219937277491413006788109271040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-4880900059612612805282721197266557 : Int) * 2386706499510041602888302592 + (2070134818422239275674296875 : Int) * 12219937277491413006788109271040000) * (12219937277491413006788109271040000 : Int) = (5718190210709252286169678802733443 : Int) * 12219937277491413006788109271040000 * 2386706499510041602888302592 := rfl
  have hBridge57 : ((q11EdgeS004G012082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G012082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS004G012082Y * q11EdgeS004G012082E0AtanValue.lo)) = N3.frac (5718190210709252286169678802733443) (12219937277491413006788109271040000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((895261512021 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-204250115755 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G012082E0LogValue.hi) - (1 : Rat)) = N3.frac (-204250115755) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5556984104937970645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (1221993727749141300678810927104000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (11948340987438316809121 : Int) * (-204250115755 : Int) * (1221993727749141300678810927104000 : Int) = (-488090005952897441837065297960271 : Int) * 5556984104937970645000 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS004G012082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G012082E0LogValue.hi) - (1 : Rat))) = N3.frac (-488090005952897441837065297960271) (1221993727749141300678810927104000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1111396820987594129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (4773412999020083205776605184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (764314116670000000 : Int) * (693372661787 : Int) * (4773412999020083205776605184 : Int) = (4140269636850449755385078125 : Int) * 1111396820987594129 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS004G012082Y * q11EdgeS004G012082E0AtanValue.hi) = N3.frac (4140269636850449755385078125) (4773412999020083205776605184) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (1221993727749141300678810927104000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (4773412999020083205776605184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1221993727749141300678810927104000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-488090005952897441837065297960271 : Int) * 4773412999020083205776605184 + (4140269636850449755385078125 : Int) * 1221993727749141300678810927104000) * (1221993727749141300678810927104000 : Int) = (571819021080817695541514702039729 : Int) * 1221993727749141300678810927104000 * 4773412999020083205776605184 := rfl
  have hBridge77 : ((q11EdgeS004G012082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G012082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS004G012082Y * q11EdgeS004G012082E0AtanValue.hi)) = N3.frac (571819021080817695541514702039729) (1221993727749141300678810927104000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (12219937277491413006788109271040000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (514504819766 : Int) * 12219937277491413006788109271040000 ≤ (5718190210709252286169678802733443 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2174230960088617480181867786272768 rfl
  have hInt80 : (5718190210709252286169678802733443 : Int) * 1099511627776 < ((514504819766 : Int)+1) * 12219937277491413006788109271040000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10045706317402795526606241484767231 rfl
  have hBridge81 : (rdn ((q11EdgeS004G012082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G012082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS004G012082Y * q11EdgeS004G012082E0AtanValue.lo))) = N3.frac (514504819766) 1099511627776 := root129_rdn_cert (514504819766 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (1221993727749141300678810927104000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((514504819776 : Int)-1) * 1221993727749141300678810927104000 < (571819021080817695541514702039729 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 96361957195306613393877530312703 rfl
  have hInt84 : (571819021080817695541514702039729 : Int) * 1099511627776 ≤ (514504819776 : Int) * 1221993727749141300678810927104000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1125631770553834687284933396791296 rfl
  have hBridge85 : (rup ((q11EdgeS004G012082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G012082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS004G012082Y * q11EdgeS004G012082E0AtanValue.hi))) = N3.frac (514504819776) 1099511627776 := root129_rup_cert (514504819776 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G012082E0.g.lo = N3.frac (257252409883) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (514504819766 : Int) * 549755813888 = (257252409883 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G012082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G012082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS004G012082Y * q11EdgeS004G012082E0AtanValue.lo))) = q11EdgeS004G012082E0.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G012082E0.g.hi = N3.frac (8039137809) (17179869184) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (514504819776 : Int) * 17179869184 = (8039137809 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G012082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G012082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS004G012082Y * q11EdgeS004G012082E0AtanValue.hi))) = q11EdgeS004G012082E0.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G012082E0.l.lo = N3.frac (1790523024035) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1790523024035 : Int) * 2199023255552 = (1790523024035 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G012082E0LogValue.lo) = q11EdgeS004G012082E0.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G012082E0.l.hi = N3.frac (895261512021) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (895261512021 : Int) * 1099511627776 = (895261512021 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G012082E0LogValue.hi) = q11EdgeS004G012082E0.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G012082E0.a.lo = N3.frac (346686330893) (274877906944) := rfl
  have hInt107 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (346686330893 : Int) * 274877906944 = (346686330893 : Int) * 274877906944 := rfl
  have hBridge110 : q11EdgeS004G012082E0AtanValue.lo = q11EdgeS004G012082E0.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G012082E0.a.hi = N3.frac (693372661787) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (693372661787 : Int) * 549755813888 = (693372661787 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS004G012082E0AtanValue.hi = q11EdgeS004G012082E0.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G012082E0_exact : edge (q11EdgeS004G012082X) q11EdgeS004G012082Y = q11EdgeS004G012082E0 := by
  rw [q11EdgeS004G012082E0U_exact]
  exact q11EdgeS004G012082E0AtU_exact

end Li2Lean.P0.Q11Data
end
