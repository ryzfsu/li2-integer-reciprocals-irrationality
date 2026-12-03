/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S001G021.Coordinates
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
def q11EdgeS001G021082E0U : Rat := ((19248522468778982441 : Rat) / 8017826439554045000)
def q11EdgeS001G021082E0LogArgument : Rat := ((371253486284412272136138782419386318481 : Rat) / 64285540814811894020098475862025000000)
def q11EdgeS001G021082E0AtanArgument : Rat := ((19248522468778982441 : Rat) / 864794226000000000)
theorem q11EdgeS001G021082E0U_exact : q11EdgeS001G021082X = q11EdgeS001G021082E0U := by
  have hBridge1 : q11EdgeS001G021082X = N3.frac (19248522468778982441) (8017826439554045000) := rfl
  have hBridge2 : q11EdgeS001G021082E0U = N3.frac (19248522468778982441) (8017826439554045000) := rfl
  have hInt3 : (8017826439554045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (8017826439554045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (19248522468778982441 : Int) * 8017826439554045000 = (19248522468778982441 : Int) * 8017826439554045000 := rfl
  have hBridge6 : q11EdgeS001G021082X = q11EdgeS001G021082E0U := by simpa only [hBridge1, hBridge2] using N3.eq hInt3 hInt4 hInt5
  exact hBridge6
theorem q11EdgeS001G021082E0LogArgument_exact : q11EdgeS001G021082E0U ^ 2 + q11EdgeS001G021082Y ^ 2 = q11EdgeS001G021082E0LogArgument := by
  have hBridge1 : q11EdgeS001G021082E0U = N3.frac (19248522468778982441) (8017826439554045000) := rfl
  have hInt2 : (8017826439554045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (8017826439554045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (64285540814811894020098475862025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (19248522468778982441 : Int) * (19248522468778982441 : Int) * (64285540814811894020098475862025000000 : Int) = (370505617231089333060138782419386318481 : Int) * 8017826439554045000 * 8017826439554045000 := rfl
  have hBridge6 : (q11EdgeS001G021082E0U * q11EdgeS001G021082E0U) = N3.frac (370505617231089333060138782419386318481) (64285540814811894020098475862025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G021082E0U ^ 2) = (q11EdgeS001G021082E0U * q11EdgeS001G021082E0U) := pow_two q11EdgeS001G021082E0U
  have hBridge8 : (q11EdgeS001G021082E0U ^ 2) = N3.frac (370505617231089333060138782419386318481) (64285540814811894020098475862025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G021082Y = N3.frac (172958845200000) (1603565287910809) := rfl
  have hInt10 : (1603565287910809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1603565287910809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (2571421632592475760803939034481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (172958845200000 : Int) * (172958845200000 : Int) * (2571421632592475760803939034481 : Int) = (29914762132917563040000000000 : Int) * 1603565287910809 * 1603565287910809 := rfl
  have hBridge14 : (q11EdgeS001G021082Y * q11EdgeS001G021082Y) = N3.frac (29914762132917563040000000000) (2571421632592475760803939034481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS001G021082Y ^ 2) = (q11EdgeS001G021082Y * q11EdgeS001G021082Y) := pow_two q11EdgeS001G021082Y
  have hBridge16 : (q11EdgeS001G021082Y ^ 2) = N3.frac (29914762132917563040000000000) (2571421632592475760803939034481) := hBridge15.trans hBridge14
  have hInt17 : (64285540814811894020098475862025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2571421632592475760803939034481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (64285540814811894020098475862025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((370505617231089333060138782419386318481 : Int) * 2571421632592475760803939034481 + (29914762132917563040000000000 : Int) * 64285540814811894020098475862025000000) * (64285540814811894020098475862025000000 : Int) = (371253486284412272136138782419386318481 : Int) * 64285540814811894020098475862025000000 * 2571421632592475760803939034481 := rfl
  have hBridge21 : ((q11EdgeS001G021082E0U ^ 2) + (q11EdgeS001G021082Y ^ 2)) = N3.frac (371253486284412272136138782419386318481) (64285540814811894020098475862025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G021082E0LogArgument = N3.frac (371253486284412272136138782419386318481) (64285540814811894020098475862025000000) := rfl
  have hInt23 : (64285540814811894020098475862025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (64285540814811894020098475862025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (371253486284412272136138782419386318481 : Int) * 64285540814811894020098475862025000000 = (371253486284412272136138782419386318481 : Int) * 64285540814811894020098475862025000000 := rfl
  have hBridge26 : ((q11EdgeS001G021082E0U ^ 2) + (q11EdgeS001G021082Y ^ 2)) = q11EdgeS001G021082E0LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G021082E0AtanArgument_exact : q11EdgeS001G021082E0U / q11EdgeS001G021082Y = q11EdgeS001G021082E0AtanArgument := by
  have hBridge1 : q11EdgeS001G021082E0U = N3.frac (19248522468778982441) (8017826439554045000) := rfl
  have hBridge2 : q11EdgeS001G021082Y = N3.frac (172958845200000) (1603565287910809) := rfl
  have hInt3 : (8017826439554045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1603565287910809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (864794226000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (172958845200000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (19248522468778982441 : Int) * 1603565287910809 * (864794226000000000 : Int) = (19248522468778982441 : Int) * 8017826439554045000 * (172958845200000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G021082E0U / q11EdgeS001G021082Y) = N3.frac (19248522468778982441) (864794226000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G021082E0AtanArgument = N3.frac (19248522468778982441) (864794226000000000) := rfl
  have hInt10 : (864794226000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (864794226000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (19248522468778982441 : Int) * 864794226000000000 = (19248522468778982441 : Int) * 864794226000000000 := rfl
  have hBridge13 : (q11EdgeS001G021082E0U / q11EdgeS001G021082Y) = q11EdgeS001G021082E0AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G021082E0LogK : Int := 3
def q11EdgeS001G021082E0LogDown : Rat := ((396859775783 : Rat) / 549755813888)
def q11EdgeS001G021082E0LogUp : Rat := ((793719551567 : Rat) / 1099511627776)
def q11EdgeS001G021082E0LogY : Rat := ((-152896038105 : Rat) / 946615589671)
theorem q11EdgeS001G021082E0LogK_exact : logRed q11EdgeS001G021082E0LogArgument = q11EdgeS001G021082E0LogK := by
  have hBridge1 : q11EdgeS001G021082E0LogArgument = N3.frac (371253486284412272136138782419386318481) (64285540814811894020098475862025000000) := rfl
  have hInt2 : (64285540814811894020098475862025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-9901493884802641551917181501988640079 : Int) * 371253486284412272136138782419386318481 + (57181818455042046354596623985897482783 : Int) * 64285540814811894020098475862025000000 = 1 := rfl
  have hBridge4 : q11EdgeS001G021082E0LogArgument.num = (371253486284412272136138782419386318481 : Int) ∧ q11EdgeS001G021082E0LogArgument.den = (64285540814811894020098475862025000000 : Nat) := N3.canonical hInt2 (-9901493884802641551917181501988640079) (57181818455042046354596623985897482783) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 128 ≤ 371253486284412272136138782419386318481 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (371253486284412272136138782419386318481 : Nat) < 2 ^ (128 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 371253486284412272136138782419386318481 = 128 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 125 ≤ 64285540814811894020098475862025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (64285540814811894020098475862025000000 : Nat) < 2 ^ (125 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 64285540814811894020098475862025000000 = 125 := N3.log2 hInt8 hInt9
  have hBridge11 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt12 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt13 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge14 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (3 : Int) = (8 : Rat) := hBridge14
  have hBridge16 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge15.trans hBridge11
  have hInt17 : (64285540814811894020098475862025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (514284326518495152160787806896200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (371253486284412272136138782419386318481 : Int) * 1 * (514284326518495152160787806896200000000 : Int) = (371253486284412272136138782419386318481 : Int) * 64285540814811894020098475862025000000 * (8 : Int) := rfl
  have hBridge22 : (q11EdgeS001G021082E0LogArgument / pow2z (3 : Int)) = N3.frac (371253486284412272136138782419386318481) (514284326518495152160787806896200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (514284326518495152160787806896200000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 514284326518495152160787806896199999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (371253486284412272136138782419386318481 : Int) * 3 ≤ (4 : Int) * 514284326518495152160787806896200000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 943376847220743792234734880326641044557 rfl
  have hBridge42 : (q11EdgeS001G021082E0LogArgument / pow2z (3 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (514284326518495152160787806896200000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 514284326518495152160787806896199999999 rfl
  have hInt45 : (2 : Int) * 514284326518495152160787806896200000000 ≤ (371253486284412272136138782419386318481 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 85191805816246512086840733465758955443 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS001G021082E0LogArgument / pow2z (3 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (128 : Int) - 125 = 3 := rfl
  have he : (Nat.log2 q11EdgeS001G021082E0LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G021082E0LogArgument.den : Int) = 3 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 371253486284412272136138782419386318481 : Int) - (Nat.log2 64285540814811894020098475862025000000 : Int)) = 3
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS001G021082E0LogArgument (3) he hBridge42 hBridge46
theorem q11EdgeS001G021082E0LogDown_exact : rdn (q11EdgeS001G021082E0LogArgument / pow2z q11EdgeS001G021082E0LogK) = q11EdgeS001G021082E0LogDown := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G021082E0LogK = pow2z (3 : Int) := by simp only [q11EdgeS001G021082E0LogK]
  have hBridge8 : pow2z q11EdgeS001G021082E0LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G021082E0LogArgument = N3.frac (371253486284412272136138782419386318481) (64285540814811894020098475862025000000) := rfl
  have hInt10 : (64285540814811894020098475862025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (514284326518495152160787806896200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (371253486284412272136138782419386318481 : Int) * 1 * (514284326518495152160787806896200000000 : Int) = (371253486284412272136138782419386318481 : Int) * 64285540814811894020098475862025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS001G021082E0LogArgument / pow2z q11EdgeS001G021082E0LogK) = N3.frac (371253486284412272136138782419386318481) (514284326518495152160787806896200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (514284326518495152160787806896200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (793719551566 : Int) * 514284326518495152160787806896200000000 ≤ (371253486284412272136138782419386318481 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 406733253671207314449676222579061728256 rfl
  have hInt18 : (371253486284412272136138782419386318481 : Int) * 1099511627776 < ((793719551566 : Int)+1) * 514284326518495152160787806896200000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 107551072847287837711111584317138271743 rfl
  have hBridge19 : (rdn (q11EdgeS001G021082E0LogArgument / pow2z q11EdgeS001G021082E0LogK)) = N3.frac (793719551566) 1099511627776 := root129_rdn_cert (793719551566 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G021082E0LogDown = N3.frac (396859775783) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (793719551566 : Int) * 549755813888 = (396859775783 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS001G021082E0LogArgument / pow2z q11EdgeS001G021082E0LogK)) = q11EdgeS001G021082E0LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G021082E0LogUp_exact : rup (q11EdgeS001G021082E0LogArgument / pow2z q11EdgeS001G021082E0LogK) = q11EdgeS001G021082E0LogUp := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G021082E0LogK = pow2z (3 : Int) := by simp only [q11EdgeS001G021082E0LogK]
  have hBridge8 : pow2z q11EdgeS001G021082E0LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G021082E0LogArgument = N3.frac (371253486284412272136138782419386318481) (64285540814811894020098475862025000000) := rfl
  have hInt10 : (64285540814811894020098475862025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (514284326518495152160787806896200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (371253486284412272136138782419386318481 : Int) * 1 * (514284326518495152160787806896200000000 : Int) = (371253486284412272136138782419386318481 : Int) * 64285540814811894020098475862025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS001G021082E0LogArgument / pow2z q11EdgeS001G021082E0LogK) = N3.frac (371253486284412272136138782419386318481) (514284326518495152160787806896200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (514284326518495152160787806896200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((793719551567 : Int)-1) * 514284326518495152160787806896200000000 < (371253486284412272136138782419386318481 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 406733253671207314449676222579061728255 rfl
  have hInt18 : (371253486284412272136138782419386318481 : Int) * 1099511627776 ≤ (793719551567 : Int) * 514284326518495152160787806896200000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 107551072847287837711111584317138271744 rfl
  have hBridge19 : (rup (q11EdgeS001G021082E0LogArgument / pow2z q11EdgeS001G021082E0LogK)) = N3.frac (793719551567) 1099511627776 := root129_rup_cert (793719551567 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G021082E0LogUp = N3.frac (793719551567) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (793719551567 : Int) * 1099511627776 = (793719551567 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS001G021082E0LogArgument / pow2z q11EdgeS001G021082E0LogK)) = q11EdgeS001G021082E0LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G021082E0LogY_exact : logCoordinate q11EdgeS001G021082E0LogDown = q11EdgeS001G021082E0LogY := by
  have hBridge1 : q11EdgeS001G021082E0LogDown = N3.frac (396859775783) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((396859775783 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-152896038105 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS001G021082E0LogDown - (1 : Rat)) = N3.frac (-152896038105) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((396859775783 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (946615589671 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS001G021082E0LogDown + (1 : Rat)) = N3.frac (946615589671) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (946615589671 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (946615589671 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-152896038105 : Int) * 549755813888 * (946615589671 : Int) = (-152896038105 : Int) * 549755813888 * (946615589671 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G021082E0LogDown - (1 : Rat)) / (q11EdgeS001G021082E0LogDown + (1 : Rat))) = N3.frac (-152896038105) (946615589671) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G021082E0LogDown = ((q11EdgeS001G021082E0LogDown - (1 : Rat)) / (q11EdgeS001G021082E0LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G021082E0LogDown = N3.frac (-152896038105) (946615589671) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G021082E0LogY = N3.frac (-152896038105) (946615589671) := rfl
  have hInt23 : (946615589671 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (946615589671 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-152896038105 : Int) * 946615589671 = (-152896038105 : Int) * 946615589671 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G021082E0LogDown = q11EdgeS001G021082E0LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G021082E0LogH0 : Rat := ((44879427024251386227647704880141855425313717900164342257359261945871992467839098533793491312717865085351568708742023167452 : Rat) / 44486398760381238300882346058495150995337202718933973237365332269557192849626252546904333675914857723031064677184651004477)
def q11EdgeS001G021082E0LogH1 : Rat := ((50437386379470132531215861293420464180701549165563311291324389894985845274087636254929328885839277 : Rat) / 148936519320532196650538291000592460118832479172618776290263492752001451682023960330187755474743591)
def q11EdgeS001G021082E0LogH2 : Rat := ((56456717883292539962240135560356819984310913272034076070747634037323280992 : Rat) / 277014590794062049409751501722368318511256485093410938875769362691460885585)
def q11EdgeS001G021082E0LogH3 : Rat := ((9015620292682724398524927429915388632528279541591 : Rat) / 61828019504862515966622857301962240513054523704237)
def q11EdgeS001G021082E0LogH4 : Rat := ((10067286606903775968689876 : Rat) / 88712026386209329146935859)
def q11EdgeS001G021082E0LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G021082E0LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G021082E0LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G021082E0LogP1 : Rat := ((23377198468205611991025 : Rat) / 896081074608175041888241)
def q11EdgeS001G021082E0LogP2 : Rat := ((546493408221874811667226395790253264680550625 : Rat) / 802961292270941765800296848077431694974734074081)
def q11EdgeS001G021082E0LogP3 : Rat := ((12775484865568876049141411210462265587400035232186416824599558140625 : Rat) / 719518417646914414051302601876281346782484376866002438638361981016781521)
def q11EdgeS001G021082E0LogP4 : Rat := ((298655045229960708003989861938311901962338625471071990079683212605762151910129153187890625 : Rat) / 644746836885420764720944982686547446401872204210470893031443691567105851437333161602544395994561)
def q11EdgeS001G021082E0LogP5 : Rat := ((6981718265871715229330460788547055514217199884949500954156850486074133979350993648027924196953421917326181640625 : Rat) / 577745438446509588323147351409027935004379256090051600485264055448794712332808474635121216570322827571832008794605857201)
def q11EdgeS001G021082E0LogP6 : Rat := ((163213013550379402937057810287290748633283128970870653625524931237521627475095734066203084799522814672008603425116785713989707275390625 : Rat) / 517706753333119559683849868887346550228694057204834550146595802606076128317732490836823041648089914103284708157622843006366126979787821447073441)
theorem q11EdgeS001G021082E0LogH6_exact : hsum (q11EdgeS001G021082E0LogY ^ 2) 6 0 = q11EdgeS001G021082E0LogH6 := by
  have hBridge1 : q11EdgeS001G021082E0LogY = N3.frac (-152896038105) (946615589671) := rfl
  have hInt2 : (946615589671 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (946615589671 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (896081074608175041888241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-152896038105 : Int) * (-152896038105 : Int) * (896081074608175041888241 : Int) = (23377198468205611991025 : Int) * 946615589671 * 946615589671 := rfl
  have hBridge6 : (q11EdgeS001G021082E0LogY * q11EdgeS001G021082E0LogY) = N3.frac (23377198468205611991025) (896081074608175041888241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G021082E0LogY ^ 2) = (q11EdgeS001G021082E0LogY * q11EdgeS001G021082E0LogY) := pow_two q11EdgeS001G021082E0LogY
  have hBridge8 : (q11EdgeS001G021082E0LogY ^ 2) = N3.frac (23377198468205611991025) (896081074608175041888241) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G021082E0LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G021082E0LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G021082E0LogH5_exact : hsum (q11EdgeS001G021082E0LogY ^ 2) 5 1 = q11EdgeS001G021082E0LogH5 := by
  have hBridge1 : q11EdgeS001G021082E0LogY = N3.frac (-152896038105) (946615589671) := rfl
  have hInt2 : (946615589671 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (946615589671 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (896081074608175041888241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-152896038105 : Int) * (-152896038105 : Int) * (896081074608175041888241 : Int) = (23377198468205611991025 : Int) * 946615589671 * 946615589671 := rfl
  have hBridge6 : (q11EdgeS001G021082E0LogY * q11EdgeS001G021082E0LogY) = N3.frac (23377198468205611991025) (896081074608175041888241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G021082E0LogY ^ 2) = (q11EdgeS001G021082E0LogY * q11EdgeS001G021082E0LogY) := pow_two q11EdgeS001G021082E0LogY
  have hBridge8 : (q11EdgeS001G021082E0LogY ^ 2) = N3.frac (23377198468205611991025) (896081074608175041888241) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G021082E0LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G021082E0LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (896081074608175041888241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (23377198468205611991025 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 896081074608175041888241 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G021082E0LogY ^ 2) * q11EdgeS001G021082E0LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G021082E0LogY ^ 2) * q11EdgeS001G021082E0LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G021082E0LogY ^ 2) * q11EdgeS001G021082E0LogH6)) = q11EdgeS001G021082E0LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G021082E0LogY ^ 2) 5 0 q11EdgeS001G021082E0LogH6 q11EdgeS001G021082E0LogH5 q11EdgeS001G021082E0LogH6_exact hBridge32
theorem q11EdgeS001G021082E0LogH4_exact : hsum (q11EdgeS001G021082E0LogY ^ 2) 4 2 = q11EdgeS001G021082E0LogH4 := by
  have hBridge1 : q11EdgeS001G021082E0LogY = N3.frac (-152896038105) (946615589671) := rfl
  have hInt2 : (946615589671 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (946615589671 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (896081074608175041888241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-152896038105 : Int) * (-152896038105 : Int) * (896081074608175041888241 : Int) = (23377198468205611991025 : Int) * 946615589671 * 946615589671 := rfl
  have hBridge6 : (q11EdgeS001G021082E0LogY * q11EdgeS001G021082E0LogY) = N3.frac (23377198468205611991025) (896081074608175041888241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G021082E0LogY ^ 2) = (q11EdgeS001G021082E0LogY * q11EdgeS001G021082E0LogY) := pow_two q11EdgeS001G021082E0LogY
  have hBridge8 : (q11EdgeS001G021082E0LogY ^ 2) = N3.frac (23377198468205611991025) (896081074608175041888241) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G021082E0LogH4 = N3.frac (10067286606903775968689876) (88712026386209329146935859) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G021082E0LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (896081074608175041888241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (9856891820689925460770651 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (23377198468205611991025 : Int) * (1 : Int) * (9856891820689925460770651 : Int) = (23377198468205611991025 : Int) * 896081074608175041888241 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G021082E0LogY ^ 2) * q11EdgeS001G021082E0LogH5) = N3.frac (23377198468205611991025) (9856891820689925460770651) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (9856891820689925460770651 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (88712026386209329146935859 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 9856891820689925460770651 + (23377198468205611991025 : Int) * 9) * (88712026386209329146935859 : Int) = (10067286606903775968689876 : Int) * 9 * 9856891820689925460770651 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G021082E0LogY ^ 2) * q11EdgeS001G021082E0LogH5)) = N3.frac (10067286606903775968689876) (88712026386209329146935859) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (88712026386209329146935859 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (88712026386209329146935859 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (10067286606903775968689876 : Int) * 88712026386209329146935859 = (10067286606903775968689876 : Int) * 88712026386209329146935859 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G021082E0LogY ^ 2) * q11EdgeS001G021082E0LogH5)) = q11EdgeS001G021082E0LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G021082E0LogY ^ 2) 4 1 q11EdgeS001G021082E0LogH5 q11EdgeS001G021082E0LogH4 q11EdgeS001G021082E0LogH5_exact hBridge32
theorem q11EdgeS001G021082E0LogH3_exact : hsum (q11EdgeS001G021082E0LogY ^ 2) 3 3 = q11EdgeS001G021082E0LogH3 := by
  have hBridge1 : q11EdgeS001G021082E0LogY = N3.frac (-152896038105) (946615589671) := rfl
  have hInt2 : (946615589671 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (946615589671 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (896081074608175041888241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-152896038105 : Int) * (-152896038105 : Int) * (896081074608175041888241 : Int) = (23377198468205611991025 : Int) * 946615589671 * 946615589671 := rfl
  have hBridge6 : (q11EdgeS001G021082E0LogY * q11EdgeS001G021082E0LogY) = N3.frac (23377198468205611991025) (896081074608175041888241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G021082E0LogY ^ 2) = (q11EdgeS001G021082E0LogY * q11EdgeS001G021082E0LogY) := pow_two q11EdgeS001G021082E0LogY
  have hBridge8 : (q11EdgeS001G021082E0LogY ^ 2) = N3.frac (23377198468205611991025) (896081074608175041888241) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G021082E0LogH3 = N3.frac (9015620292682724398524927429915388632528279541591) (61828019504862515966622857301962240513054523704237) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G021082E0LogH4 = N3.frac (10067286606903775968689876) (88712026386209329146935859) := rfl
  have hInt19 : (896081074608175041888241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (88712026386209329146935859 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (8832574214980359423803265328851748644722074814891 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (23377198468205611991025 : Int) * (10067286606903775968689876 : Int) * (8832574214980359423803265328851748644722074814891 : Int) = (26149439671766424960237443009091426829457818100 : Int) * 896081074608175041888241 * 88712026386209329146935859 := rfl
  have hBridge23 : ((q11EdgeS001G021082E0LogY ^ 2) * q11EdgeS001G021082E0LogH4) = N3.frac (26149439671766424960237443009091426829457818100) (8832574214980359423803265328851748644722074814891) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (8832574214980359423803265328851748644722074814891 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (61828019504862515966622857301962240513054523704237 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 8832574214980359423803265328851748644722074814891 + (26149439671766424960237443009091426829457818100 : Int) * 7) * (61828019504862515966622857301962240513054523704237 : Int) = (9015620292682724398524927429915388632528279541591 : Int) * 7 * 8832574214980359423803265328851748644722074814891 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G021082E0LogY ^ 2) * q11EdgeS001G021082E0LogH4)) = N3.frac (9015620292682724398524927429915388632528279541591) (61828019504862515966622857301962240513054523704237) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (61828019504862515966622857301962240513054523704237 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (61828019504862515966622857301962240513054523704237 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (9015620292682724398524927429915388632528279541591 : Int) * 61828019504862515966622857301962240513054523704237 = (9015620292682724398524927429915388632528279541591 : Int) * 61828019504862515966622857301962240513054523704237 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G021082E0LogY ^ 2) * q11EdgeS001G021082E0LogH4)) = q11EdgeS001G021082E0LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G021082E0LogY ^ 2) 3 2 q11EdgeS001G021082E0LogH4 q11EdgeS001G021082E0LogH3 q11EdgeS001G021082E0LogH4_exact hBridge32
theorem q11EdgeS001G021082E0LogH2_exact : hsum (q11EdgeS001G021082E0LogY ^ 2) 2 4 = q11EdgeS001G021082E0LogH2 := by
  have hBridge1 : q11EdgeS001G021082E0LogY = N3.frac (-152896038105) (946615589671) := rfl
  have hInt2 : (946615589671 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (946615589671 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (896081074608175041888241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-152896038105 : Int) * (-152896038105 : Int) * (896081074608175041888241 : Int) = (23377198468205611991025 : Int) * 946615589671 * 946615589671 := rfl
  have hBridge6 : (q11EdgeS001G021082E0LogY * q11EdgeS001G021082E0LogY) = N3.frac (23377198468205611991025) (896081074608175041888241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G021082E0LogY ^ 2) = (q11EdgeS001G021082E0LogY * q11EdgeS001G021082E0LogY) := pow_two q11EdgeS001G021082E0LogY
  have hBridge8 : (q11EdgeS001G021082E0LogY ^ 2) = N3.frac (23377198468205611991025) (896081074608175041888241) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G021082E0LogH2 = N3.frac (56456717883292539962240135560356819984310913272034076070747634037323280992) (277014590794062049409751501722368318511256485093410938875769362691460885585) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G021082E0LogH3 = N3.frac (9015620292682724398524927429915388632528279541591) (61828019504862515966622857301962240513054523704237) := rfl
  have hInt19 : (896081074608175041888241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (61828019504862515966622857301962240513054523704237 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (55402918158812409881950300344473663702251297018682187775153872538292177117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (23377198468205611991025 : Int) * (9015620292682724398524927429915388632528279541591 : Int) * (55402918158812409881950300344473663702251297018682187775153872538292177117 : Int) = (210759944896026016057967043176631256411923250670377659118752299806220775 : Int) * 896081074608175041888241 * 61828019504862515966622857301962240513054523704237 := rfl
  have hBridge23 : ((q11EdgeS001G021082E0LogY ^ 2) * q11EdgeS001G021082E0LogH3) = N3.frac (210759944896026016057967043176631256411923250670377659118752299806220775) (55402918158812409881950300344473663702251297018682187775153872538292177117) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (55402918158812409881950300344473663702251297018682187775153872538292177117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (277014590794062049409751501722368318511256485093410938875769362691460885585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 55402918158812409881950300344473663702251297018682187775153872538292177117 + (210759944896026016057967043176631256411923250670377659118752299806220775 : Int) * 5) * (277014590794062049409751501722368318511256485093410938875769362691460885585 : Int) = (56456717883292539962240135560356819984310913272034076070747634037323280992 : Int) * 5 * 55402918158812409881950300344473663702251297018682187775153872538292177117 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G021082E0LogY ^ 2) * q11EdgeS001G021082E0LogH3)) = N3.frac (56456717883292539962240135560356819984310913272034076070747634037323280992) (277014590794062049409751501722368318511256485093410938875769362691460885585) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (277014590794062049409751501722368318511256485093410938875769362691460885585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (277014590794062049409751501722368318511256485093410938875769362691460885585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (56456717883292539962240135560356819984310913272034076070747634037323280992 : Int) * 277014590794062049409751501722368318511256485093410938875769362691460885585 = (56456717883292539962240135560356819984310913272034076070747634037323280992 : Int) * 277014590794062049409751501722368318511256485093410938875769362691460885585 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G021082E0LogY ^ 2) * q11EdgeS001G021082E0LogH3)) = q11EdgeS001G021082E0LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G021082E0LogY ^ 2) 2 3 q11EdgeS001G021082E0LogH3 q11EdgeS001G021082E0LogH2 q11EdgeS001G021082E0LogH3_exact hBridge32
theorem q11EdgeS001G021082E0LogH1_exact : hsum (q11EdgeS001G021082E0LogY ^ 2) 1 5 = q11EdgeS001G021082E0LogH1 := by
  have hBridge1 : q11EdgeS001G021082E0LogY = N3.frac (-152896038105) (946615589671) := rfl
  have hInt2 : (946615589671 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (946615589671 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (896081074608175041888241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-152896038105 : Int) * (-152896038105 : Int) * (896081074608175041888241 : Int) = (23377198468205611991025 : Int) * 946615589671 * 946615589671 := rfl
  have hBridge6 : (q11EdgeS001G021082E0LogY * q11EdgeS001G021082E0LogY) = N3.frac (23377198468205611991025) (896081074608175041888241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G021082E0LogY ^ 2) = (q11EdgeS001G021082E0LogY * q11EdgeS001G021082E0LogY) := pow_two q11EdgeS001G021082E0LogY
  have hBridge8 : (q11EdgeS001G021082E0LogY ^ 2) = N3.frac (23377198468205611991025) (896081074608175041888241) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G021082E0LogH1 = N3.frac (50437386379470132531215861293420464180701549165563311291324389894985845274087636254929328885839277) (148936519320532196650538291000592460118832479172618776290263492752001451682023960330187755474743591) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G021082E0LogH2 = N3.frac (56456717883292539962240135560356819984310913272034076070747634037323280992) (277014590794062049409751501722368318511256485093410938875769362691460885585) := rfl
  have hInt19 : (896081074608175041888241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (277014590794062049409751501722368318511256485093410938875769362691460885585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (49645506440177398883512763666864153372944159724206258763421164250667150560674653443395918491581197 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (23377198468205611991025 : Int) * (56456717883292539962240135560356819984310913272034076070747634037323280992 : Int) * (49645506440177398883512763666864153372944159724206258763421164250667150560674653443395918491581197 : Int) = (263959979764244549234365875518770269252463147119017509301075214772898237804327603844470131419360 : Int) * 896081074608175041888241 * 277014590794062049409751501722368318511256485093410938875769362691460885585 := rfl
  have hBridge23 : ((q11EdgeS001G021082E0LogY ^ 2) * q11EdgeS001G021082E0LogH2) = N3.frac (263959979764244549234365875518770269252463147119017509301075214772898237804327603844470131419360) (49645506440177398883512763666864153372944159724206258763421164250667150560674653443395918491581197) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (49645506440177398883512763666864153372944159724206258763421164250667150560674653443395918491581197 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (148936519320532196650538291000592460118832479172618776290263492752001451682023960330187755474743591 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 49645506440177398883512763666864153372944159724206258763421164250667150560674653443395918491581197 + (263959979764244549234365875518770269252463147119017509301075214772898237804327603844470131419360 : Int) * 3) * (148936519320532196650538291000592460118832479172618776290263492752001451682023960330187755474743591 : Int) = (50437386379470132531215861293420464180701549165563311291324389894985845274087636254929328885839277 : Int) * 3 * 49645506440177398883512763666864153372944159724206258763421164250667150560674653443395918491581197 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G021082E0LogY ^ 2) * q11EdgeS001G021082E0LogH2)) = N3.frac (50437386379470132531215861293420464180701549165563311291324389894985845274087636254929328885839277) (148936519320532196650538291000592460118832479172618776290263492752001451682023960330187755474743591) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (148936519320532196650538291000592460118832479172618776290263492752001451682023960330187755474743591 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (148936519320532196650538291000592460118832479172618776290263492752001451682023960330187755474743591 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (50437386379470132531215861293420464180701549165563311291324389894985845274087636254929328885839277 : Int) * 148936519320532196650538291000592460118832479172618776290263492752001451682023960330187755474743591 = (50437386379470132531215861293420464180701549165563311291324389894985845274087636254929328885839277 : Int) * 148936519320532196650538291000592460118832479172618776290263492752001451682023960330187755474743591 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G021082E0LogY ^ 2) * q11EdgeS001G021082E0LogH2)) = q11EdgeS001G021082E0LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G021082E0LogY ^ 2) 1 4 q11EdgeS001G021082E0LogH2 q11EdgeS001G021082E0LogH1 q11EdgeS001G021082E0LogH2_exact hBridge32
theorem q11EdgeS001G021082E0LogH0_exact : hsum (q11EdgeS001G021082E0LogY ^ 2) 0 6 = q11EdgeS001G021082E0LogH0 := by
  have hBridge1 : q11EdgeS001G021082E0LogY = N3.frac (-152896038105) (946615589671) := rfl
  have hInt2 : (946615589671 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (946615589671 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (896081074608175041888241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-152896038105 : Int) * (-152896038105 : Int) * (896081074608175041888241 : Int) = (23377198468205611991025 : Int) * 946615589671 * 946615589671 := rfl
  have hBridge6 : (q11EdgeS001G021082E0LogY * q11EdgeS001G021082E0LogY) = N3.frac (23377198468205611991025) (896081074608175041888241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G021082E0LogY ^ 2) = (q11EdgeS001G021082E0LogY * q11EdgeS001G021082E0LogY) := pow_two q11EdgeS001G021082E0LogY
  have hBridge8 : (q11EdgeS001G021082E0LogY ^ 2) = N3.frac (23377198468205611991025) (896081074608175041888241) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G021082E0LogH0 = N3.frac (44879427024251386227647704880141855425313717900164342257359261945871992467839098533793491312717865085351568708742023167452) (44486398760381238300882346058495150995337202718933973237365332269557192849626252546904333675914857723031064677184651004477) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G021082E0LogH1 = N3.frac (50437386379470132531215861293420464180701549165563311291324389894985845274087636254929328885839277) (148936519320532196650538291000592460118832479172618776290263492752001451682023960330187755474743591) := rfl
  have hInt19 : (896081074608175041888241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (148936519320532196650538291000592460118832479172618776290263492752001451682023960330187755474743591 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (44486398760381238300882346058495150995337202718933973237365332269557192849626252546904333675914857723031064677184651004477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (23377198468205611991025 : Int) * (50437386379470132531215861293420464180701549165563311291324389894985845274087636254929328885839277 : Int) * (44486398760381238300882346058495150995337202718933973237365332269557192849626252546904333675914857723031064677184651004477 : Int) = (393028263870147926765358821646704429976515181230369019993929676314799618212845986889157636803007362320504031557372162975 : Int) * 896081074608175041888241 * 148936519320532196650538291000592460118832479172618776290263492752001451682023960330187755474743591 := rfl
  have hBridge23 : ((q11EdgeS001G021082E0LogY ^ 2) * q11EdgeS001G021082E0LogH1) = N3.frac (393028263870147926765358821646704429976515181230369019993929676314799618212845986889157636803007362320504031557372162975) (44486398760381238300882346058495150995337202718933973237365332269557192849626252546904333675914857723031064677184651004477) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (44486398760381238300882346058495150995337202718933973237365332269557192849626252546904333675914857723031064677184651004477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (44486398760381238300882346058495150995337202718933973237365332269557192849626252546904333675914857723031064677184651004477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 44486398760381238300882346058495150995337202718933973237365332269557192849626252546904333675914857723031064677184651004477 + (393028263870147926765358821646704429976515181230369019993929676314799618212845986889157636803007362320504031557372162975 : Int) * 1) * (44486398760381238300882346058495150995337202718933973237365332269557192849626252546904333675914857723031064677184651004477 : Int) = (44879427024251386227647704880141855425313717900164342257359261945871992467839098533793491312717865085351568708742023167452 : Int) * 1 * 44486398760381238300882346058495150995337202718933973237365332269557192849626252546904333675914857723031064677184651004477 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G021082E0LogY ^ 2) * q11EdgeS001G021082E0LogH1)) = N3.frac (44879427024251386227647704880141855425313717900164342257359261945871992467839098533793491312717865085351568708742023167452) (44486398760381238300882346058495150995337202718933973237365332269557192849626252546904333675914857723031064677184651004477) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (44486398760381238300882346058495150995337202718933973237365332269557192849626252546904333675914857723031064677184651004477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (44486398760381238300882346058495150995337202718933973237365332269557192849626252546904333675914857723031064677184651004477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (44879427024251386227647704880141855425313717900164342257359261945871992467839098533793491312717865085351568708742023167452 : Int) * 44486398760381238300882346058495150995337202718933973237365332269557192849626252546904333675914857723031064677184651004477 = (44879427024251386227647704880141855425313717900164342257359261945871992467839098533793491312717865085351568708742023167452 : Int) * 44486398760381238300882346058495150995337202718933973237365332269557192849626252546904333675914857723031064677184651004477 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G021082E0LogY ^ 2) * q11EdgeS001G021082E0LogH1)) = q11EdgeS001G021082E0LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G021082E0LogY ^ 2) 0 5 q11EdgeS001G021082E0LogH1 q11EdgeS001G021082E0LogH0 q11EdgeS001G021082E0LogH1_exact hBridge32
theorem q11EdgeS001G021082E0LogP0_exact : (q11EdgeS001G021082E0LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G021082E0LogP0 := by
  have hBridge1 : q11EdgeS001G021082E0LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G021082E0LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G021082E0LogP1_exact : (q11EdgeS001G021082E0LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G021082E0LogP1 := by
  have hBridge1 : q11EdgeS001G021082E0LogP1 = N3.frac (23377198468205611991025) (896081074608175041888241) := rfl
  have hBridge2 : q11EdgeS001G021082E0LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G021082E0LogY = N3.frac (-152896038105) (946615589671) := rfl
  have hInt4 : (946615589671 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (946615589671 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (896081074608175041888241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-152896038105 : Int) * (-152896038105 : Int) * (896081074608175041888241 : Int) = (23377198468205611991025 : Int) * 946615589671 * 946615589671 := rfl
  have hBridge8 : (q11EdgeS001G021082E0LogY * q11EdgeS001G021082E0LogY) = N3.frac (23377198468205611991025) (896081074608175041888241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G021082E0LogY ^ 2) = (q11EdgeS001G021082E0LogY * q11EdgeS001G021082E0LogY) := pow_two q11EdgeS001G021082E0LogY
  have hBridge10 : (q11EdgeS001G021082E0LogY ^ 2) = N3.frac (23377198468205611991025) (896081074608175041888241) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (896081074608175041888241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (896081074608175041888241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (23377198468205611991025 : Int) * (896081074608175041888241 : Int) = (23377198468205611991025 : Int) * 1 * 896081074608175041888241 := rfl
  have hBridge15 : (q11EdgeS001G021082E0LogP0 * (q11EdgeS001G021082E0LogY ^ 2)) = N3.frac (23377198468205611991025) (896081074608175041888241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (896081074608175041888241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (896081074608175041888241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (23377198468205611991025 : Int) * 896081074608175041888241 = (23377198468205611991025 : Int) * 896081074608175041888241 := rfl
  have hBridge19 : (q11EdgeS001G021082E0LogP0 * (q11EdgeS001G021082E0LogY ^ 2)) = q11EdgeS001G021082E0LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G021082E0LogY ^ 2) 0 q11EdgeS001G021082E0LogP0 q11EdgeS001G021082E0LogP1 q11EdgeS001G021082E0LogP0_exact hBridge19
theorem q11EdgeS001G021082E0LogP2_exact : (q11EdgeS001G021082E0LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G021082E0LogP2 := by
  have hBridge1 : q11EdgeS001G021082E0LogP2 = N3.frac (546493408221874811667226395790253264680550625) (802961292270941765800296848077431694974734074081) := rfl
  have hBridge2 : q11EdgeS001G021082E0LogP1 = N3.frac (23377198468205611991025) (896081074608175041888241) := rfl
  have hBridge3 : q11EdgeS001G021082E0LogY = N3.frac (-152896038105) (946615589671) := rfl
  have hInt4 : (946615589671 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (946615589671 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (896081074608175041888241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-152896038105 : Int) * (-152896038105 : Int) * (896081074608175041888241 : Int) = (23377198468205611991025 : Int) * 946615589671 * 946615589671 := rfl
  have hBridge8 : (q11EdgeS001G021082E0LogY * q11EdgeS001G021082E0LogY) = N3.frac (23377198468205611991025) (896081074608175041888241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G021082E0LogY ^ 2) = (q11EdgeS001G021082E0LogY * q11EdgeS001G021082E0LogY) := pow_two q11EdgeS001G021082E0LogY
  have hBridge10 : (q11EdgeS001G021082E0LogY ^ 2) = N3.frac (23377198468205611991025) (896081074608175041888241) := hBridge9.trans hBridge8
  have hInt11 : (896081074608175041888241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (896081074608175041888241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (802961292270941765800296848077431694974734074081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (23377198468205611991025 : Int) * (23377198468205611991025 : Int) * (802961292270941765800296848077431694974734074081 : Int) = (546493408221874811667226395790253264680550625 : Int) * 896081074608175041888241 * 896081074608175041888241 := rfl
  have hBridge15 : (q11EdgeS001G021082E0LogP1 * (q11EdgeS001G021082E0LogY ^ 2)) = N3.frac (546493408221874811667226395790253264680550625) (802961292270941765800296848077431694974734074081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (802961292270941765800296848077431694974734074081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (802961292270941765800296848077431694974734074081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (546493408221874811667226395790253264680550625 : Int) * 802961292270941765800296848077431694974734074081 = (546493408221874811667226395790253264680550625 : Int) * 802961292270941765800296848077431694974734074081 := rfl
  have hBridge19 : (q11EdgeS001G021082E0LogP1 * (q11EdgeS001G021082E0LogY ^ 2)) = q11EdgeS001G021082E0LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G021082E0LogY ^ 2) 1 q11EdgeS001G021082E0LogP1 q11EdgeS001G021082E0LogP2 q11EdgeS001G021082E0LogP1_exact hBridge19
theorem q11EdgeS001G021082E0LogP3_exact : (q11EdgeS001G021082E0LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G021082E0LogP3 := by
  have hBridge1 : q11EdgeS001G021082E0LogP3 = N3.frac (12775484865568876049141411210462265587400035232186416824599558140625) (719518417646914414051302601876281346782484376866002438638361981016781521) := rfl
  have hBridge2 : q11EdgeS001G021082E0LogP2 = N3.frac (546493408221874811667226395790253264680550625) (802961292270941765800296848077431694974734074081) := rfl
  have hBridge3 : q11EdgeS001G021082E0LogY = N3.frac (-152896038105) (946615589671) := rfl
  have hInt4 : (946615589671 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (946615589671 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (896081074608175041888241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-152896038105 : Int) * (-152896038105 : Int) * (896081074608175041888241 : Int) = (23377198468205611991025 : Int) * 946615589671 * 946615589671 := rfl
  have hBridge8 : (q11EdgeS001G021082E0LogY * q11EdgeS001G021082E0LogY) = N3.frac (23377198468205611991025) (896081074608175041888241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G021082E0LogY ^ 2) = (q11EdgeS001G021082E0LogY * q11EdgeS001G021082E0LogY) := pow_two q11EdgeS001G021082E0LogY
  have hBridge10 : (q11EdgeS001G021082E0LogY ^ 2) = N3.frac (23377198468205611991025) (896081074608175041888241) := hBridge9.trans hBridge8
  have hInt11 : (802961292270941765800296848077431694974734074081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (896081074608175041888241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (719518417646914414051302601876281346782484376866002438638361981016781521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (546493408221874811667226395790253264680550625 : Int) * (23377198468205611991025 : Int) * (719518417646914414051302601876281346782484376866002438638361981016781521 : Int) = (12775484865568876049141411210462265587400035232186416824599558140625 : Int) * 802961292270941765800296848077431694974734074081 * 896081074608175041888241 := rfl
  have hBridge15 : (q11EdgeS001G021082E0LogP2 * (q11EdgeS001G021082E0LogY ^ 2)) = N3.frac (12775484865568876049141411210462265587400035232186416824599558140625) (719518417646914414051302601876281346782484376866002438638361981016781521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (719518417646914414051302601876281346782484376866002438638361981016781521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (719518417646914414051302601876281346782484376866002438638361981016781521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (12775484865568876049141411210462265587400035232186416824599558140625 : Int) * 719518417646914414051302601876281346782484376866002438638361981016781521 = (12775484865568876049141411210462265587400035232186416824599558140625 : Int) * 719518417646914414051302601876281346782484376866002438638361981016781521 := rfl
  have hBridge19 : (q11EdgeS001G021082E0LogP2 * (q11EdgeS001G021082E0LogY ^ 2)) = q11EdgeS001G021082E0LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G021082E0LogY ^ 2) 2 q11EdgeS001G021082E0LogP2 q11EdgeS001G021082E0LogP3 q11EdgeS001G021082E0LogP2_exact hBridge19
theorem q11EdgeS001G021082E0LogP4_exact : (q11EdgeS001G021082E0LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G021082E0LogP4 := by
  have hBridge1 : q11EdgeS001G021082E0LogP4 = N3.frac (298655045229960708003989861938311901962338625471071990079683212605762151910129153187890625) (644746836885420764720944982686547446401872204210470893031443691567105851437333161602544395994561) := rfl
  have hBridge2 : q11EdgeS001G021082E0LogP3 = N3.frac (12775484865568876049141411210462265587400035232186416824599558140625) (719518417646914414051302601876281346782484376866002438638361981016781521) := rfl
  have hBridge3 : q11EdgeS001G021082E0LogY = N3.frac (-152896038105) (946615589671) := rfl
  have hInt4 : (946615589671 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (946615589671 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (896081074608175041888241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-152896038105 : Int) * (-152896038105 : Int) * (896081074608175041888241 : Int) = (23377198468205611991025 : Int) * 946615589671 * 946615589671 := rfl
  have hBridge8 : (q11EdgeS001G021082E0LogY * q11EdgeS001G021082E0LogY) = N3.frac (23377198468205611991025) (896081074608175041888241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G021082E0LogY ^ 2) = (q11EdgeS001G021082E0LogY * q11EdgeS001G021082E0LogY) := pow_two q11EdgeS001G021082E0LogY
  have hBridge10 : (q11EdgeS001G021082E0LogY ^ 2) = N3.frac (23377198468205611991025) (896081074608175041888241) := hBridge9.trans hBridge8
  have hInt11 : (719518417646914414051302601876281346782484376866002438638361981016781521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (896081074608175041888241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (644746836885420764720944982686547446401872204210470893031443691567105851437333161602544395994561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (12775484865568876049141411210462265587400035232186416824599558140625 : Int) * (23377198468205611991025 : Int) * (644746836885420764720944982686547446401872204210470893031443691567105851437333161602544395994561 : Int) = (298655045229960708003989861938311901962338625471071990079683212605762151910129153187890625 : Int) * 719518417646914414051302601876281346782484376866002438638361981016781521 * 896081074608175041888241 := rfl
  have hBridge15 : (q11EdgeS001G021082E0LogP3 * (q11EdgeS001G021082E0LogY ^ 2)) = N3.frac (298655045229960708003989861938311901962338625471071990079683212605762151910129153187890625) (644746836885420764720944982686547446401872204210470893031443691567105851437333161602544395994561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (644746836885420764720944982686547446401872204210470893031443691567105851437333161602544395994561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (644746836885420764720944982686547446401872204210470893031443691567105851437333161602544395994561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (298655045229960708003989861938311901962338625471071990079683212605762151910129153187890625 : Int) * 644746836885420764720944982686547446401872204210470893031443691567105851437333161602544395994561 = (298655045229960708003989861938311901962338625471071990079683212605762151910129153187890625 : Int) * 644746836885420764720944982686547446401872204210470893031443691567105851437333161602544395994561 := rfl
  have hBridge19 : (q11EdgeS001G021082E0LogP3 * (q11EdgeS001G021082E0LogY ^ 2)) = q11EdgeS001G021082E0LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G021082E0LogY ^ 2) 3 q11EdgeS001G021082E0LogP3 q11EdgeS001G021082E0LogP4 q11EdgeS001G021082E0LogP3_exact hBridge19
theorem q11EdgeS001G021082E0LogP5_exact : (q11EdgeS001G021082E0LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G021082E0LogP5 := by
  have hBridge1 : q11EdgeS001G021082E0LogP5 = N3.frac (6981718265871715229330460788547055514217199884949500954156850486074133979350993648027924196953421917326181640625) (577745438446509588323147351409027935004379256090051600485264055448794712332808474635121216570322827571832008794605857201) := rfl
  have hBridge2 : q11EdgeS001G021082E0LogP4 = N3.frac (298655045229960708003989861938311901962338625471071990079683212605762151910129153187890625) (644746836885420764720944982686547446401872204210470893031443691567105851437333161602544395994561) := rfl
  have hBridge3 : q11EdgeS001G021082E0LogY = N3.frac (-152896038105) (946615589671) := rfl
  have hInt4 : (946615589671 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (946615589671 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (896081074608175041888241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-152896038105 : Int) * (-152896038105 : Int) * (896081074608175041888241 : Int) = (23377198468205611991025 : Int) * 946615589671 * 946615589671 := rfl
  have hBridge8 : (q11EdgeS001G021082E0LogY * q11EdgeS001G021082E0LogY) = N3.frac (23377198468205611991025) (896081074608175041888241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G021082E0LogY ^ 2) = (q11EdgeS001G021082E0LogY * q11EdgeS001G021082E0LogY) := pow_two q11EdgeS001G021082E0LogY
  have hBridge10 : (q11EdgeS001G021082E0LogY ^ 2) = N3.frac (23377198468205611991025) (896081074608175041888241) := hBridge9.trans hBridge8
  have hInt11 : (644746836885420764720944982686547446401872204210470893031443691567105851437333161602544395994561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (896081074608175041888241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (577745438446509588323147351409027935004379256090051600485264055448794712332808474635121216570322827571832008794605857201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (298655045229960708003989861938311901962338625471071990079683212605762151910129153187890625 : Int) * (23377198468205611991025 : Int) * (577745438446509588323147351409027935004379256090051600485264055448794712332808474635121216570322827571832008794605857201 : Int) = (6981718265871715229330460788547055514217199884949500954156850486074133979350993648027924196953421917326181640625 : Int) * 644746836885420764720944982686547446401872204210470893031443691567105851437333161602544395994561 * 896081074608175041888241 := rfl
  have hBridge15 : (q11EdgeS001G021082E0LogP4 * (q11EdgeS001G021082E0LogY ^ 2)) = N3.frac (6981718265871715229330460788547055514217199884949500954156850486074133979350993648027924196953421917326181640625) (577745438446509588323147351409027935004379256090051600485264055448794712332808474635121216570322827571832008794605857201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (577745438446509588323147351409027935004379256090051600485264055448794712332808474635121216570322827571832008794605857201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (577745438446509588323147351409027935004379256090051600485264055448794712332808474635121216570322827571832008794605857201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (6981718265871715229330460788547055514217199884949500954156850486074133979350993648027924196953421917326181640625 : Int) * 577745438446509588323147351409027935004379256090051600485264055448794712332808474635121216570322827571832008794605857201 = (6981718265871715229330460788547055514217199884949500954156850486074133979350993648027924196953421917326181640625 : Int) * 577745438446509588323147351409027935004379256090051600485264055448794712332808474635121216570322827571832008794605857201 := rfl
  have hBridge19 : (q11EdgeS001G021082E0LogP4 * (q11EdgeS001G021082E0LogY ^ 2)) = q11EdgeS001G021082E0LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G021082E0LogY ^ 2) 4 q11EdgeS001G021082E0LogP4 q11EdgeS001G021082E0LogP5 q11EdgeS001G021082E0LogP4_exact hBridge19
theorem q11EdgeS001G021082E0LogP6_exact : (q11EdgeS001G021082E0LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G021082E0LogP6 := by
  have hBridge1 : q11EdgeS001G021082E0LogP6 = N3.frac (163213013550379402937057810287290748633283128970870653625524931237521627475095734066203084799522814672008603425116785713989707275390625) (517706753333119559683849868887346550228694057204834550146595802606076128317732490836823041648089914103284708157622843006366126979787821447073441) := rfl
  have hBridge2 : q11EdgeS001G021082E0LogP5 = N3.frac (6981718265871715229330460788547055514217199884949500954156850486074133979350993648027924196953421917326181640625) (577745438446509588323147351409027935004379256090051600485264055448794712332808474635121216570322827571832008794605857201) := rfl
  have hBridge3 : q11EdgeS001G021082E0LogY = N3.frac (-152896038105) (946615589671) := rfl
  have hInt4 : (946615589671 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (946615589671 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (896081074608175041888241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-152896038105 : Int) * (-152896038105 : Int) * (896081074608175041888241 : Int) = (23377198468205611991025 : Int) * 946615589671 * 946615589671 := rfl
  have hBridge8 : (q11EdgeS001G021082E0LogY * q11EdgeS001G021082E0LogY) = N3.frac (23377198468205611991025) (896081074608175041888241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G021082E0LogY ^ 2) = (q11EdgeS001G021082E0LogY * q11EdgeS001G021082E0LogY) := pow_two q11EdgeS001G021082E0LogY
  have hBridge10 : (q11EdgeS001G021082E0LogY ^ 2) = N3.frac (23377198468205611991025) (896081074608175041888241) := hBridge9.trans hBridge8
  have hInt11 : (577745438446509588323147351409027935004379256090051600485264055448794712332808474635121216570322827571832008794605857201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (896081074608175041888241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (517706753333119559683849868887346550228694057204834550146595802606076128317732490836823041648089914103284708157622843006366126979787821447073441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (6981718265871715229330460788547055514217199884949500954156850486074133979350993648027924196953421917326181640625 : Int) * (23377198468205611991025 : Int) * (517706753333119559683849868887346550228694057204834550146595802606076128317732490836823041648089914103284708157622843006366126979787821447073441 : Int) = (163213013550379402937057810287290748633283128970870653625524931237521627475095734066203084799522814672008603425116785713989707275390625 : Int) * 577745438446509588323147351409027935004379256090051600485264055448794712332808474635121216570322827571832008794605857201 * 896081074608175041888241 := rfl
  have hBridge15 : (q11EdgeS001G021082E0LogP5 * (q11EdgeS001G021082E0LogY ^ 2)) = N3.frac (163213013550379402937057810287290748633283128970870653625524931237521627475095734066203084799522814672008603425116785713989707275390625) (517706753333119559683849868887346550228694057204834550146595802606076128317732490836823041648089914103284708157622843006366126979787821447073441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (517706753333119559683849868887346550228694057204834550146595802606076128317732490836823041648089914103284708157622843006366126979787821447073441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (517706753333119559683849868887346550228694057204834550146595802606076128317732490836823041648089914103284708157622843006366126979787821447073441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (163213013550379402937057810287290748633283128970870653625524931237521627475095734066203084799522814672008603425116785713989707275390625 : Int) * 517706753333119559683849868887346550228694057204834550146595802606076128317732490836823041648089914103284708157622843006366126979787821447073441 = (163213013550379402937057810287290748633283128970870653625524931237521627475095734066203084799522814672008603425116785713989707275390625 : Int) * 517706753333119559683849868887346550228694057204834550146595802606076128317732490836823041648089914103284708157622843006366126979787821447073441 := rfl
  have hBridge19 : (q11EdgeS001G021082E0LogP5 * (q11EdgeS001G021082E0LogY ^ 2)) = q11EdgeS001G021082E0LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G021082E0LogY ^ 2) 5 q11EdgeS001G021082E0LogP5 q11EdgeS001G021082E0LogP6 q11EdgeS001G021082E0LogP5_exact hBridge19
def q11EdgeS001G021082E0LogPositive : QI := ⟨((964024497313 : Rat) / 549755813888), ((964024497429 : Rat) / 549755813888)⟩
theorem q11EdgeS001G021082E0LogPositive_exact : logPos q11EdgeS001G021082E0LogArgument q11EdgeS001G021082E0LogK = q11EdgeS001G021082E0LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G021082E0LogArgument q11EdgeS001G021082E0LogK q11EdgeS001G021082E0LogDown q11EdgeS001G021082E0LogUp q11EdgeS001G021082E0LogY q11EdgeS001G021082E0LogH0 q11EdgeS001G021082E0LogP6 q11EdgeS001G021082E0LogPositive
    q11EdgeS001G021082E0LogDown_exact q11EdgeS001G021082E0LogUp_exact q11EdgeS001G021082E0LogY_exact q11EdgeS001G021082E0LogH0_exact q11EdgeS001G021082E0LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G021082E0LogDown = N3.frac (396859775783) (549755813888) := rfl
  have hBridge5 : q11EdgeS001G021082E0LogUp = N3.frac (793719551567) (1099511627776) := rfl
  have hBridge6 : q11EdgeS001G021082E0LogY = N3.frac (-152896038105) (946615589671) := rfl
  have hBridge7 : q11EdgeS001G021082E0LogH0 = N3.frac (44879427024251386227647704880141855425313717900164342257359261945871992467839098533793491312717865085351568708742023167452) (44486398760381238300882346058495150995337202718933973237365332269557192849626252546904333675914857723031064677184651004477) := rfl
  have hBridge8 : q11EdgeS001G021082E0LogP6 = N3.frac (163213013550379402937057810287290748633283128970870653625524931237521627475095734066203084799522814672008603425116785713989707275390625) (517706753333119559683849868887346550228694057204834550146595802606076128317732490836823041648089914103284708157622843006366126979787821447073441) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (396859775783 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 396859775782 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G021082E0LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (946615589671 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 946615589670 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-152896038105 : Int) * 1 < (0 : Int) * 946615589671 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 152896038104 rfl
  have hBridge16 : q11EdgeS001G021082E0LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS001G021082E0LogY) = N3.frac (152896038105) (946615589671) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-152896038105) (946615589671))
  have hInt18 : (946615589671 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (44486398760381238300882346058495150995337202718933973237365332269557192849626252546904333675914857723031064677184651004477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (42111518594897529326954912133756270018345308723267347552603516856799726831408419886649811408251486053877119686844087670753337815957067 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-152896038105 : Int) * (44879427024251386227647704880141855425313717900164342257359261945871992467839098533793491312717865085351568708742023167452 : Int) * (42111518594897529326954912133756270018345308723267347552603516856799726831408419886649811408251486053877119686844087670753337815957067 : Int) = (-6861886584430506707761495689869963584914167193642747859543463431150720607814999796431739277950297171204162526613346020825533787758460 : Int) * 946615589671 * 44486398760381238300882346058495150995337202718933973237365332269557192849626252546904333675914857723031064677184651004477 := rfl
  have hBridge22 : (q11EdgeS001G021082E0LogY * q11EdgeS001G021082E0LogH0) = N3.frac (-6861886584430506707761495689869963584914167193642747859543463431150720607814999796431739277950297171204162526613346020825533787758460) (42111518594897529326954912133756270018345308723267347552603516856799726831408419886649811408251486053877119686844087670753337815957067) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (42111518594897529326954912133756270018345308723267347552603516856799726831408419886649811408251486053877119686844087670753337815957067 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (42111518594897529326954912133756270018345308723267347552603516856799726831408419886649811408251486053877119686844087670753337815957067 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-6861886584430506707761495689869963584914167193642747859543463431150720607814999796431739277950297171204162526613346020825533787758460 : Int) * (42111518594897529326954912133756270018345308723267347552603516856799726831408419886649811408251486053877119686844087670753337815957067 : Int) = (-13723773168861013415522991379739927169828334387285495719086926862301441215629999592863478555900594342408325053226692041651067575516920 : Int) * 1 * 42111518594897529326954912133756270018345308723267347552603516856799726831408419886649811408251486053877119686844087670753337815957067 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS001G021082E0LogY * q11EdgeS001G021082E0LogH0)) = N3.frac (-13723773168861013415522991379739927169828334387285495719086926862301441215629999592863478555900594342408325053226692041651067575516920) (42111518594897529326954912133756270018345308723267347552603516856799726831408419886649811408251486053877119686844087670753337815957067) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (946615589671 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (517706753333119559683849868887346550228694057204834550146595802606076128317732490836823041648089914103284708157622843006366126979787821447073441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (490069283583089916684071421972231591315262844865207863719013805177244272735007003059134847809986425709708593210625291546090729697892310897585885869458027911 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (152896038105 : Int) * (163213013550379402937057810287290748633283128970870653625524931237521627475095734066203084799522814672008603425116785713989707275390625 : Int) * (490069283583089916684071421972231591315262844865207863719013805177244272735007003059134847809986425709708593210625291546090729697892310897585885869458027911 : Int) = (24954623139030690528671539878273467300248433958383868891754516287119611560193852294309133446176386557908280506174489582601289915155920728759765625 : Int) * 946615589671 * 517706753333119559683849868887346550228694057204834550146595802606076128317732490836823041648089914103284708157622843006366126979787821447073441 := rfl
  have hBridge32 : ((-q11EdgeS001G021082E0LogY) * q11EdgeS001G021082E0LogP6) = N3.frac (24954623139030690528671539878273467300248433958383868891754516287119611560193852294309133446176386557908280506174489582601289915155920728759765625) (490069283583089916684071421972231591315262844865207863719013805177244272735007003059134847809986425709708593210625291546090729697892310897585885869458027911) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (946615589671 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (946615589671 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (896081074608175041888241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-152896038105 : Int) * (-152896038105 : Int) * (896081074608175041888241 : Int) = (23377198468205611991025 : Int) * 946615589671 * 946615589671 := rfl
  have hBridge37 : (q11EdgeS001G021082E0LogY * q11EdgeS001G021082E0LogY) = N3.frac (23377198468205611991025) (896081074608175041888241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS001G021082E0LogY ^ 2) = (q11EdgeS001G021082E0LogY * q11EdgeS001G021082E0LogY) := pow_two q11EdgeS001G021082E0LogY
  have hBridge39 : (q11EdgeS001G021082E0LogY ^ 2) = N3.frac (23377198468205611991025) (896081074608175041888241) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (896081074608175041888241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (896081074608175041888241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 896081074608175041888241 - (23377198468205611991025 : Int) * 1) * (896081074608175041888241 : Int) = (872703876139969429897216 : Int) * 1 * 896081074608175041888241 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS001G021082E0LogY ^ 2)) = N3.frac (872703876139969429897216) (896081074608175041888241) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (490069283583089916684071421972231591315262844865207863719013805177244272735007003059134847809986425709708593210625291546090729697892310897585885869458027911 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (896081074608175041888241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (477284227375421726185597933213152497623802041738310435597407236557116321832547741379914423074618778503500659250040915688284277041245411403090084394629595136 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (872703876139969429897216 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (24954623139030690528671539878273467300248433958383868891754516287119611560193852294309133446176386557908280506174489582601289915155920728759765625 : Int) * 896081074608175041888241 * (477284227375421726185597933213152497623802041738310435597407236557116321832547741379914423074618778503500659250040915688284277041245411403090084394629595136 : Int) = (24954623139030690528671539878273467300248433958383868891754516287119611560193852294309133446176386557908280506174489582601289915155920728759765625 : Int) * 490069283583089916684071421972231591315262844865207863719013805177244272735007003059134847809986425709708593210625291546090729697892310897585885869458027911 * (872703876139969429897216 : Int) := rfl
  have hBridge50 : (((-q11EdgeS001G021082E0LogY) * q11EdgeS001G021082E0LogP6) / ((1 : Rat) - (q11EdgeS001G021082E0LogY ^ 2))) = N3.frac (24954623139030690528671539878273467300248433958383868891754516287119611560193852294309133446176386557908280506174489582601289915155920728759765625) (477284227375421726185597933213152497623802041738310435597407236557116321832547741379914423074618778503500659250040915688284277041245411403090084394629595136) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (477284227375421726185597933213152497623802041738310435597407236557116321832547741379914423074618778503500659250040915688284277041245411403090084394629595136 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (238642113687710863092798966606576248811901020869155217798703618278558160916273870689957211537309389251750329625020457844142138520622705701545042197314797568 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (24954623139030690528671539878273467300248433958383868891754516287119611560193852294309133446176386557908280506174489582601289915155920728759765625 : Int) * (238642113687710863092798966606576248811901020869155217798703618278558160916273870689957211537309389251750329625020457844142138520622705701545042197314797568 : Int) = (24954623139030690528671539878273467300248433958383868891754516287119611560193852294309133446176386557908280506174489582601289915155920728759765625 : Int) * 1 * 477284227375421726185597933213152497623802041738310435597407236557116321832547741379914423074618778503500659250040915688284277041245411403090084394629595136 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS001G021082E0LogY) * q11EdgeS001G021082E0LogP6) / ((1 : Rat) - (q11EdgeS001G021082E0LogY ^ 2)))) = N3.frac (24954623139030690528671539878273467300248433958383868891754516287119611560193852294309133446176386557908280506174489582601289915155920728759765625) (238642113687710863092798966606576248811901020869155217798703618278558160916273870689957211537309389251750329625020457844142138520622705701545042197314797568) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge61 : (q11EdgeS001G021082E0LogK : Rat) = (3 : Rat) := by simp only [q11EdgeS001G021082E0LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS001G021082E0LogK : Rat) = N3.frac (3) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (3 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS001G021082E0LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((793719551567 : Int) * 549755813888 - (396859775783 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge71 : (q11EdgeS001G021082E0LogUp - q11EdgeS001G021082E0LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (793719551566 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (396859775783 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 549755813888 * (793719551566 : Int) = (1 : Int) * 1099511627776 * (396859775783 : Int) := rfl
  have hBridge77 : ((q11EdgeS001G021082E0LogUp - q11EdgeS001G021082E0LogDown) / q11EdgeS001G021082E0LogDown) = N3.frac (1) (793719551566) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (42111518594897529326954912133756270018345308723267347552603516856799726831408419886649811408251486053877119686844087670753337815957067 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (238642113687710863092798966606576248811901020869155217798703618278558160916273870689957211537309389251750329625020457844142138520622705701545042197314797568 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (18375442753953736458145520428706371158516378606924951770500178607448978390553088043126705288372822972384775381126575253998944666087948339018968249193239412736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-13723773168861013415522991379739927169828334387285495719086926862301441215629999592863478555900594342408325053226692041651067575516920 : Int) * 238642113687710863092798966606576248811901020869155217798703618278558160916273870689957211537309389251750329625020457844142138520622705701545042197314797568 - (24954623139030690528671539878273467300248433958383868891754516287119611560193852294309133446176386557908280506174489582601289915155920728759765625 : Int) * 42111518594897529326954912133756270018345308723267347552603516856799726831408419886649811408251486053877119686844087670753337815957067) * (18375442753953736458145520428706371158516378606924951770500178607448978390553088043126705288372822972384775381126575253998944666087948339018968249193239412736 : Int) = (-5988395021786864791454912490616967653368503823436796275016899312197233209430131565677839863953478593584164762707573522711436985998360653571726855151336400485 : Int) * 42111518594897529326954912133756270018345308723267347552603516856799726831408419886649811408251486053877119686844087670753337815957067 * 238642113687710863092798966606576248811901020869155217798703618278558160916273870689957211537309389251750329625020457844142138520622705701545042197314797568 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS001G021082E0LogY * q11EdgeS001G021082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS001G021082E0LogY) * q11EdgeS001G021082E0LogP6) / ((1 : Rat) - (q11EdgeS001G021082E0LogY ^ 2))))) = N3.frac (-5988395021786864791454912490616967653368503823436796275016899312197233209430131565677839863953478593584164762707573522711436985998360653571726855151336400485) (18375442753953736458145520428706371158516378606924951770500178607448978390553088043126705288372822972384775381126575253998944666087948339018968249193239412736) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (3 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (2079441541679835928251 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS001G021082E0LogK : Rat) * L2.lo) = N3.frac (2079441541679835928251) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (18375442753953736458145520428706371158516378606924951770500178607448978390553088043126705288372822972384775381126575253998944666087948339018968249193239412736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (8762093903519504765579948629716096476801099112951732526064004234051217265392822286189415592371379362289798441470420481681320508045171899327739834400768000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-5988395021786864791454912490616967653368503823436796275016899312197233209430131565677839863953478593584164762707573522711436985998360653571726855151336400485 : Int) * 1000000000000000000000 + (2079441541679835928251 : Int) * 18375442753953736458145520428706371158516378606924951770500178607448978390553088043126705288372822972384775381126575253998944666087948339018968249193239412736) * (8762093903519504765579948629716096476801099112951732526064004234051217265392822286189415592371379362289798441470420481681320508045171899327739834400768000000000000000000000 : Int) = (15364772790691501127927942627540764959193148176362216577629305494138288181330514166018261555789435673122444984223191809599357851387153496213222746392354628135330707648781143 : Int) * 18375442753953736458145520428706371158516378606924951770500178607448978390553088043126705288372822972384775381126575253998944666087948339018968249193239412736 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS001G021082E0LogY * q11EdgeS001G021082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS001G021082E0LogY) * q11EdgeS001G021082E0LogP6) / ((1 : Rat) - (q11EdgeS001G021082E0LogY ^ 2))))) + ((q11EdgeS001G021082E0LogK : Rat) * L2.lo)) = N3.frac (15364772790691501127927942627540764959193148176362216577629305494138288181330514166018261555789435673122444984223191809599357851387153496213222746392354628135330707648781143) (8762093903519504765579948629716096476801099112951732526064004234051217265392822286189415592371379362289798441470420481681320508045171899327739834400768000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (42111518594897529326954912133756270018345308723267347552603516856799726831408419886649811408251486053877119686844087670753337815957067 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (238642113687710863092798966606576248811901020869155217798703618278558160916273870689957211537309389251750329625020457844142138520622705701545042197314797568 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (18375442753953736458145520428706371158516378606924951770500178607448978390553088043126705288372822972384775381126575253998944666087948339018968249193239412736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-13723773168861013415522991379739927169828334387285495719086926862301441215629999592863478555900594342408325053226692041651067575516920 : Int) * 238642113687710863092798966606576248811901020869155217798703618278558160916273870689957211537309389251750329625020457844142138520622705701545042197314797568 + (24954623139030690528671539878273467300248433958383868891754516287119611560193852294309133446176386557908280506174489582601289915155920728759765625 : Int) * 42111518594897529326954912133756270018345308723267347552603516856799726831408419886649811408251486053877119686844087670753337815957067) * (18375442753953736458145520428706371158516378606924951770500178607448978390553088043126705288372822972384775381126575253998944666087948339018968249193239412736 : Int) = (-5988395017943852828044186149201550512114389859198537445425783502867037701213711385407986610629872042873001232789698324760565590277762006637715062922332494235 : Int) * 42111518594897529326954912133756270018345308723267347552603516856799726831408419886649811408251486053877119686844087670753337815957067 * 238642113687710863092798966606576248811901020869155217798703618278558160916273870689957211537309389251750329625020457844142138520622705701545042197314797568 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS001G021082E0LogY * q11EdgeS001G021082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS001G021082E0LogY) * q11EdgeS001G021082E0LogP6) / ((1 : Rat) - (q11EdgeS001G021082E0LogY ^ 2))))) = N3.frac (-5988395017943852828044186149201550512114389859198537445425783502867037701213711385407986610629872042873001232789698324760565590277762006637715062922332494235) (18375442753953736458145520428706371158516378606924951770500178607448978390553088043126705288372822972384775381126575253998944666087948339018968249193239412736) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (18375442753953736458145520428706371158516378606924951770500178607448978390553088043126705288372822972384775381126575253998944666087948339018968249193239412736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (793719551566 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (18375442753953736458145520428706371158516378606924951770500178607448978390553088043126705288372822972384775381126575253998944666087948339018968249193239412736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-5988395017943852828044186149201550512114389859198537445425783502867037701213711385407986610629872042873001232789698324760565590277762006637715062922332494235 : Int) * 793719551566 + (1 : Int) * 18375442753953736458145520428706371158516378606924951770500178607448978390553088043126705288372822972384775381126575253998944666087948339018968249193239412736) * (18375442753953736458145520428706371158516378606924951770500178607448978390553088043126705288372822972384775381126575253998944666087948339018968249193239412736 : Int) = (-5988395017920701775864988611802450065537617154255978927537597036050641189910730324036769603393750831096616229635163627409183431174166179232610977200082147739 : Int) * 18375442753953736458145520428706371158516378606924951770500178607448978390553088043126705288372822972384775381126575253998944666087948339018968249193239412736 * 793719551566 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS001G021082E0LogY * q11EdgeS001G021082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS001G021082E0LogY) * q11EdgeS001G021082E0LogP6) / ((1 : Rat) - (q11EdgeS001G021082E0LogY ^ 2))))) + ((q11EdgeS001G021082E0LogUp - q11EdgeS001G021082E0LogDown) / q11EdgeS001G021082E0LogDown)) = N3.frac (-5988395017920701775864988611802450065537617154255978927537597036050641189910730324036769603393750831096616229635163627409183431174166179232610977200082147739) (18375442753953736458145520428706371158516378606924951770500178607448978390553088043126705288372822972384775381126575253998944666087948339018968249193239412736) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (3 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (1039720770839917964127 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS001G021082E0LogK : Rat) * L2.hi) = N3.frac (1039720770839917964127) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (18375442753953736458145520428706371158516378606924951770500178607448978390553088043126705288372822972384775381126575253998944666087948339018968249193239412736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (8762093903519504765579948629716096476801099112951732526064004234051217265392822286189415592371379362289798441470420481681320508045171899327739834400768000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-5988395017920701775864988611802450065537617154255978927537597036050641189910730324036769603393750831096616229635163627409183431174166179232610977200082147739 : Int) * 500000000000000000000 + (1039720770839917964127 : Int) * 18375442753953736458145520428706371158516378606924951770500178607448978390553088043126705288372822972384775381126575253998944666087948339018968249193239412736) * (8762093903519504765579948629716096476801099112951732526064004234051217265392822286189415592371379362289798441470420481681320508045171899327739834400768000000000000000000000 : Int) = (15364772792535031313458152267603277737096382291231780853826191276364548783724094496611092783917576612175469585652906186153564642772601093765099153991573996956978783109014697 : Int) * 18375442753953736458145520428706371158516378606924951770500178607448978390553088043126705288372822972384775381126575253998944666087948339018968249193239412736 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS001G021082E0LogY * q11EdgeS001G021082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS001G021082E0LogY) * q11EdgeS001G021082E0LogP6) / ((1 : Rat) - (q11EdgeS001G021082E0LogY ^ 2))))) + ((q11EdgeS001G021082E0LogUp - q11EdgeS001G021082E0LogDown) / q11EdgeS001G021082E0LogDown)) + ((q11EdgeS001G021082E0LogK : Rat) * L2.hi)) = N3.frac (15364772792535031313458152267603277737096382291231780853826191276364548783724094496611092783917576612175469585652906186153564642772601093765099153991573996956978783109014697) (8762093903519504765579948629716096476801099112951732526064004234051217265392822286189415592371379362289798441470420481681320508045171899327739834400768000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (8762093903519504765579948629716096476801099112951732526064004234051217265392822286189415592371379362289798441470420481681320508045171899327739834400768000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1928048994626 : Int) * 8762093903519504765579948629716096476801099112951732526064004234051217265392822286189415592371379362289798441470420481681320508045171899327739834400768000000000000000000000 ≤ (15364772790691501127927942627540764959193148176362216577629305494138288181330514166018261555789435673122444984223191809599357851387153496213222746392354628135330707648781143 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2221539559156447093238808173100689679618363310082846590112621168772252293576290273638438979610834831022350639712357922445815104374320871434597180251865982989328242303827968 rfl
  have hInt115 : (15364772790691501127927942627540764959193148176362216577629305494138288181330514166018261555789435673122444984223191809599357851387153496213222746392354628135330707648781143 : Int) * 1099511627776 < ((1928048994626 : Int)+1) * 8762093903519504765579948629716096476801099112951732526064004234051217265392822286189415592371379362289798441470420481681320508045171899327739834400768000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6540554344363057672341140456615406797182735802868885935951383065278964971816532012550976612760544531267447801758062559235505403670851027893142654148902017010671757696172031 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS001G021082E0LogY * q11EdgeS001G021082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS001G021082E0LogY) * q11EdgeS001G021082E0LogP6) / ((1 : Rat) - (q11EdgeS001G021082E0LogY ^ 2))))) + ((q11EdgeS001G021082E0LogK : Rat) * L2.lo))) = N3.frac (1928048994626) 1099511627776 := root129_rdn_cert (1928048994626 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (8762093903519504765579948629716096476801099112951732526064004234051217265392822286189415592371379362289798441470420481681320508045171899327739834400768000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1928048994858 : Int)-1) * 8762093903519504765579948629716096476801099112951732526064004234051217265392822286189415592371379362289798441470420481681320508045171899327739834400768000000000000000000000 < (15364772792535031313458152267603277737096382291231780853826191276364548783724094496611092783917576612175469585652906186153564642772601093765099153991573996956978783109014697 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5160722992662929211931161537866909393613651459329770146874487174284895090574416879500878552758489636237781679910145750788319968551793649315639873672036459288403557977423871 rfl
  have hInt119 : (15364772792535031313458152267603277737096382291231780853826191276364548783724094496611092783917576612175469585652906186153564642772601093765099153991573996956978783109014697 : Int) * 1099511627776 ≤ (1928048994858 : Int) * 8762093903519504765579948629716096476801099112951732526064004234051217265392822286189415592371379362289798441470420481681320508045171899327739834400768000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3601370910856575553648787091849187083187447653621962379189517059766322174818405406688537039612889726052016761560274730893000539493378250012099960728731540711596442022576128 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS001G021082E0LogY * q11EdgeS001G021082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS001G021082E0LogY) * q11EdgeS001G021082E0LogP6) / ((1 : Rat) - (q11EdgeS001G021082E0LogY ^ 2))))) + ((q11EdgeS001G021082E0LogUp - q11EdgeS001G021082E0LogDown) / q11EdgeS001G021082E0LogDown)) + ((q11EdgeS001G021082E0LogK : Rat) * L2.hi))) = N3.frac (1928048994858) 1099511627776 := root129_rup_cert (1928048994858 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS001G021082E0LogPositive.lo = N3.frac (964024497313) (549755813888) := rfl
  have hBridge122 : q11EdgeS001G021082E0LogPositive.hi = N3.frac (964024497429) (549755813888) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1928048994626 : Int) * 549755813888 = (964024497313 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS001G021082E0LogY * q11EdgeS001G021082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS001G021082E0LogY) * q11EdgeS001G021082E0LogP6) / ((1 : Rat) - (q11EdgeS001G021082E0LogY ^ 2))))) + ((q11EdgeS001G021082E0LogK : Rat) * L2.lo))) = q11EdgeS001G021082E0LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1928048994858 : Int) * 549755813888 = (964024497429 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS001G021082E0LogY * q11EdgeS001G021082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS001G021082E0LogY) * q11EdgeS001G021082E0LogP6) / ((1 : Rat) - (q11EdgeS001G021082E0LogY ^ 2))))) + ((q11EdgeS001G021082E0LogUp - q11EdgeS001G021082E0LogDown) / q11EdgeS001G021082E0LogDown)) + ((q11EdgeS001G021082E0LogK : Rat) * L2.hi))) = q11EdgeS001G021082E0LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS001G021082E0LogValue : QI := ⟨((964024497313 : Rat) / 549755813888), ((964024497429 : Rat) / 549755813888)⟩
theorem q11EdgeS001G021082E0LogValue_exact : logI q11EdgeS001G021082E0LogArgument = q11EdgeS001G021082E0LogValue := by
  refine q11LogI082_exact q11EdgeS001G021082E0LogArgument q11EdgeS001G021082E0LogK q11EdgeS001G021082E0LogPositive q11EdgeS001G021082E0LogValue q11EdgeS001G021082E0LogK_exact q11EdgeS001G021082E0LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G021082E0LogArgument = N3.frac (371253486284412272136138782419386318481) (64285540814811894020098475862025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (64285540814811894020098475862025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 64285540814811894020098475862024999999 rfl
  have hInt7 : (0 : Int) * 64285540814811894020098475862025000000 < (371253486284412272136138782419386318481 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 371253486284412272136138782419386318480 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G021082E0LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G021082E0LogPositive.lo = N3.frac (964024497313) (549755813888) := rfl
  have hBridge10 : q11EdgeS001G021082E0LogPositive.hi = N3.frac (964024497429) (549755813888) := rfl
  have hBridge11 : q11EdgeS001G021082E0LogValue.lo = N3.frac (964024497313) (549755813888) := rfl
  have hBridge12 : q11EdgeS001G021082E0LogValue.hi = N3.frac (964024497429) (549755813888) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (964024497313 : Int) * 549755813888 = (964024497313 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS001G021082E0LogPositive.lo = q11EdgeS001G021082E0LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (964024497429 : Int) * 549755813888 = (964024497429 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS001G021082E0LogPositive.hi = q11EdgeS001G021082E0LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G021082E0AtanMagnitude : Rat := ((19248522468778982441 : Rat) / 864794226000000000)
def q11EdgeS001G021082E0AtanReduced : Rat := ((864794226000000000 : Rat) / 19248522468778982441)
def q11EdgeS001G021082E0AtanRatio : Rat := ((864794226000000000 : Rat) / 19248522468778982441)
def q11EdgeS001G021082E0AtanDown : Rat := ((49398664685 : Rat) / 1099511627776)
def q11EdgeS001G021082E0AtanUp : Rat := ((24699332343 : Rat) / 549755813888)
def q11EdgeS001G021082E0AtanIndex : Nat := 0
theorem q11EdgeS001G021082E0AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G021082E0AtanArgument = q11EdgeS001G021082E0AtanMagnitude := by
  have hBridge1 : q11EdgeS001G021082E0AtanArgument = N3.frac (19248522468778982441) (864794226000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (864794226000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 864794225999999999 rfl
  have hInt5 : (0 : Int) * 864794226000000000 ≤ (19248522468778982441 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 19248522468778982441 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G021082E0AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G021082E0AtanMagnitude = N3.frac (19248522468778982441) (864794226000000000) := rfl
  have hInt8 : (864794226000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (864794226000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (19248522468778982441 : Int) * 864794226000000000 = (19248522468778982441 : Int) * 864794226000000000 := rfl
  have hBridge11 : q11EdgeS001G021082E0AtanArgument = q11EdgeS001G021082E0AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G021082E0AtanReduced_exact : q11AtanPArg082 q11EdgeS001G021082E0AtanMagnitude = q11EdgeS001G021082E0AtanReduced := by
  have hBridge1 : q11EdgeS001G021082E0AtanMagnitude = N3.frac (19248522468778982441) (864794226000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (864794226000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 864794225999999999 rfl
  have hInt5 : (1 : Int) * 864794226000000000 < (19248522468778982441 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 18383728242778982440 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G021082E0AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (864794226000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (19248522468778982441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (19248522468778982441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 864794226000000000 * (19248522468778982441 : Int) = (864794226000000000 : Int) * 1 * (19248522468778982441 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G021082E0AtanMagnitude) = N3.frac (864794226000000000) (19248522468778982441) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G021082E0AtanReduced = N3.frac (864794226000000000) (19248522468778982441) := rfl
  have hInt14 : (19248522468778982441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (19248522468778982441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (864794226000000000 : Int) * 19248522468778982441 = (864794226000000000 : Int) * 19248522468778982441 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G021082E0AtanMagnitude) = q11EdgeS001G021082E0AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G021082E0AtanIndex_exact : atIdx q11EdgeS001G021082E0AtanReduced = q11EdgeS001G021082E0AtanIndex := by
  have hBridge1 : q11EdgeS001G021082E0AtanReduced = N3.frac (864794226000000000) (19248522468778982441) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (19248522468778982441 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 19248522468778982440 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (864794226000000000 : Int) * 8 < (1 : Int) * 19248522468778982441 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12330168660778982440 rfl
  have hBridge13 : q11EdgeS001G021082E0AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS001G021082E0AtanIndex]
theorem q11EdgeS001G021082E0AtanRatio_exact : (q11EdgeS001G021082E0AtanReduced - (q11EdgeS001G021082E0AtanIndex : Rat) / 4) / (1 + q11EdgeS001G021082E0AtanReduced * ((q11EdgeS001G021082E0AtanIndex : Rat) / 4)) = q11EdgeS001G021082E0AtanRatio := by
  have hBridge1 : q11EdgeS001G021082E0AtanReduced = N3.frac (864794226000000000) (19248522468778982441) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS001G021082E0AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS001G021082E0AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS001G021082E0AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G021082E0AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (19248522468778982441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (19248522468778982441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((864794226000000000 : Int) * 1 - (0 : Int) * 19248522468778982441) * (19248522468778982441 : Int) = (864794226000000000 : Int) * 19248522468778982441 * 1 := rfl
  have hBridge16 : (q11EdgeS001G021082E0AtanReduced - ((q11EdgeS001G021082E0AtanIndex : Rat) / (4 : Rat))) = N3.frac (864794226000000000) (19248522468778982441) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (19248522468778982441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (864794226000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 19248522468778982441 * 1 := rfl
  have hBridge22 : (q11EdgeS001G021082E0AtanReduced * ((q11EdgeS001G021082E0AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G021082E0AtanReduced * ((q11EdgeS001G021082E0AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (19248522468778982441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (19248522468778982441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (864794226000000000 : Int) * 1 * (19248522468778982441 : Int) = (864794226000000000 : Int) * 19248522468778982441 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G021082E0AtanReduced - ((q11EdgeS001G021082E0AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G021082E0AtanReduced * ((q11EdgeS001G021082E0AtanIndex : Rat) / (4 : Rat))))) = N3.frac (864794226000000000) (19248522468778982441) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G021082E0AtanRatio = N3.frac (864794226000000000) (19248522468778982441) := rfl
  have hInt35 : (19248522468778982441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (19248522468778982441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (864794226000000000 : Int) * 19248522468778982441 = (864794226000000000 : Int) * 19248522468778982441 := rfl
  have hBridge38 : ((q11EdgeS001G021082E0AtanReduced - ((q11EdgeS001G021082E0AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G021082E0AtanReduced * ((q11EdgeS001G021082E0AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G021082E0AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G021082E0AtanDown_exact : rdn q11EdgeS001G021082E0AtanRatio = q11EdgeS001G021082E0AtanDown := by
  have hBridge1 : q11EdgeS001G021082E0AtanRatio = N3.frac (864794226000000000) (19248522468778982441) := rfl
  have hInt2 : 0 < (19248522468778982441 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (49398664685 : Int) * 19248522468778982441 ≤ (864794226000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3644686397538203915 rfl
  have hInt4 : (864794226000000000 : Int) * 1099511627776 < ((49398664685 : Int)+1) * 19248522468778982441 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15603836071240778525 rfl
  have hBridge5 : (rdn q11EdgeS001G021082E0AtanRatio) = N3.frac (49398664685) 1099511627776 := root129_rdn_cert (49398664685 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G021082E0AtanDown = N3.frac (49398664685) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (49398664685 : Int) * 1099511627776 = (49398664685 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G021082E0AtanRatio) = q11EdgeS001G021082E0AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G021082E0AtanUp_exact : rup q11EdgeS001G021082E0AtanRatio = q11EdgeS001G021082E0AtanUp := by
  have hBridge1 : q11EdgeS001G021082E0AtanRatio = N3.frac (864794226000000000) (19248522468778982441) := rfl
  have hInt2 : 0 < (19248522468778982441 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((49398664686 : Int)-1) * 19248522468778982441 < (864794226000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3644686397538203914 rfl
  have hInt4 : (864794226000000000 : Int) * 1099511627776 ≤ (49398664686 : Int) * 19248522468778982441 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 15603836071240778526 rfl
  have hBridge5 : (rup q11EdgeS001G021082E0AtanRatio) = N3.frac (49398664686) 1099511627776 := root129_rup_cert (49398664686 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G021082E0AtanUp = N3.frac (24699332343) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (49398664686 : Int) * 549755813888 = (24699332343 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G021082E0AtanRatio) = q11EdgeS001G021082E0AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G021082E0AtanH0 : Rat := ((1788296581368052310974644991106317458969820652000548179732661180070512348293719533278325707835620026525791764675603844299593 : Rat) / (693 * 2 ^ 400))
def q11EdgeS001G021082E0AtanH1 : Rat := ((492816290267460495645234564203376169334415195637369618104464236819961780660604582236582859733597471 : Rat) / (693 * 2 ^ 320))
def q11EdgeS001G021082E0AtanH2 : Rat := ((1222662416179435790381881835170917899784873169579063921363339161758110100893 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS001G021082E0AtanH3 : Rat := ((144461883029026617617271457967495322357131138346799 : Rat) / (693 * 2 ^ 160))
def q11EdgeS001G021082E0AtanH4 : Rat := ((13276221963106971326424911 : Rat) / (99 * 2 ^ 80))
def q11EdgeS001G021082E0AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G021082E0AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G021082E0AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G021082E0AtanP1 : Rat := ((2440228072661066149225 : Rat) / (1 * 2 ^ 80))
def q11EdgeS001G021082E0AtanP2 : Rat := ((5954713046603141534012580542051169968100625 : Rat) / (1 * 2 ^ 160))
def q11EdgeS001G021082E0AtanP3 : Rat := ((14530857940962089438144448580551597398241419759463246256065765625 : Rat) / (1 * 2 ^ 240))
def q11EdgeS001G021082E0AtanP4 : Rat := ((35458607467385667638702111873806755668087137648655685313585775511712918980070125390625 : Rat) / (1 * 2 ^ 320))
def q11EdgeS001G021082E0AtanP5 : Rat := ((86527089359383815717768320124020270357803928943670482671759467271727564894492091740602462937443367666015625 : Rat) / (1 * 2 ^ 400))
def q11EdgeS001G021082E0AtanP6 : Rat := ((211145832500421013503428415134248918019225786231514874767784781585351976476499678485505652751464383444434917645113825117431640625 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS001G021082E0AtanH6_exact : hsum (-q11EdgeS001G021082E0AtanDown ^ 2) 6 0 = q11EdgeS001G021082E0AtanH6 := by
  have hBridge1 : q11EdgeS001G021082E0AtanDown = N3.frac (49398664685) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (49398664685 : Int) * (49398664685 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2440228072661066149225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G021082E0AtanDown * q11EdgeS001G021082E0AtanDown) = N3.frac (2440228072661066149225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G021082E0AtanDown ^ 2) = (q11EdgeS001G021082E0AtanDown * q11EdgeS001G021082E0AtanDown) := pow_two q11EdgeS001G021082E0AtanDown
  have hBridge8 : (q11EdgeS001G021082E0AtanDown ^ 2) = N3.frac (2440228072661066149225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G021082E0AtanDown ^ 2)) = N3.frac (-2440228072661066149225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2440228072661066149225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G021082E0AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G021082E0AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G021082E0AtanH5_exact : hsum (-q11EdgeS001G021082E0AtanDown ^ 2) 5 1 = q11EdgeS001G021082E0AtanH5 := by
  have hBridge1 : q11EdgeS001G021082E0AtanDown = N3.frac (49398664685) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (49398664685 : Int) * (49398664685 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2440228072661066149225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G021082E0AtanDown * q11EdgeS001G021082E0AtanDown) = N3.frac (2440228072661066149225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G021082E0AtanDown ^ 2) = (q11EdgeS001G021082E0AtanDown * q11EdgeS001G021082E0AtanDown) := pow_two q11EdgeS001G021082E0AtanDown
  have hBridge8 : (q11EdgeS001G021082E0AtanDown ^ 2) = N3.frac (2440228072661066149225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G021082E0AtanDown ^ 2)) = N3.frac (-2440228072661066149225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2440228072661066149225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G021082E0AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G021082E0AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-2440228072661066149225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G021082E0AtanDown ^ 2)) * q11EdgeS001G021082E0AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G021082E0AtanDown ^ 2)) * q11EdgeS001G021082E0AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G021082E0AtanDown ^ 2)) * q11EdgeS001G021082E0AtanH6)) = q11EdgeS001G021082E0AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G021082E0AtanDown ^ 2) 5 0 q11EdgeS001G021082E0AtanH6 q11EdgeS001G021082E0AtanH5 q11EdgeS001G021082E0AtanH6_exact hBridge33
private theorem root158SharedFracBridge_ef4a33515414c063 : q11EdgeS001G021082E0AtanH4 = N3.frac (13276221963106971326424911) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G021082E0AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G021082E0AtanH4_exact : hsum (-q11EdgeS001G021082E0AtanDown ^ 2) 4 2 = q11EdgeS001G021082E0AtanH4 := by
  have hBridge1 : q11EdgeS001G021082E0AtanDown = N3.frac (49398664685) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (49398664685 : Int) * (49398664685 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2440228072661066149225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G021082E0AtanDown * q11EdgeS001G021082E0AtanDown) = N3.frac (2440228072661066149225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G021082E0AtanDown ^ 2) = (q11EdgeS001G021082E0AtanDown * q11EdgeS001G021082E0AtanDown) := pow_two q11EdgeS001G021082E0AtanDown
  have hBridge8 : (q11EdgeS001G021082E0AtanDown ^ 2) = N3.frac (2440228072661066149225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G021082E0AtanDown ^ 2)) = N3.frac (-2440228072661066149225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2440228072661066149225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G021082E0AtanH4 = N3.frac (13276221963106971326424911) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_ef4a33515414c063
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G021082E0AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-2440228072661066149225 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-2440228072661066149225 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G021082E0AtanDown ^ 2)) * q11EdgeS001G021082E0AtanH5) = N3.frac (-2440228072661066149225) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-2440228072661066149225 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13276221963106971326424911 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G021082E0AtanDown ^ 2)) * q11EdgeS001G021082E0AtanH5)) = N3.frac (13276221963106971326424911) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13276221963106971326424911 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13276221963106971326424911 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G021082E0AtanDown ^ 2)) * q11EdgeS001G021082E0AtanH5)) = q11EdgeS001G021082E0AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G021082E0AtanDown ^ 2) 4 1 q11EdgeS001G021082E0AtanH5 q11EdgeS001G021082E0AtanH4 q11EdgeS001G021082E0AtanH5_exact hBridge33
private theorem root158SharedFracBridge_b31469c3a5edf322 : q11EdgeS001G021082E0AtanH3 = N3.frac (144461883029026617617271457967495322357131138346799) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G021082E0AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G021082E0AtanH3_exact : hsum (-q11EdgeS001G021082E0AtanDown ^ 2) 3 3 = q11EdgeS001G021082E0AtanH3 := by
  have hBridge1 : q11EdgeS001G021082E0AtanDown = N3.frac (49398664685) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (49398664685 : Int) * (49398664685 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2440228072661066149225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G021082E0AtanDown * q11EdgeS001G021082E0AtanDown) = N3.frac (2440228072661066149225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G021082E0AtanDown ^ 2) = (q11EdgeS001G021082E0AtanDown * q11EdgeS001G021082E0AtanDown) := pow_two q11EdgeS001G021082E0AtanDown
  have hBridge8 : (q11EdgeS001G021082E0AtanDown ^ 2) = N3.frac (2440228072661066149225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G021082E0AtanDown ^ 2)) = N3.frac (-2440228072661066149225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2440228072661066149225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G021082E0AtanH3 = N3.frac (144461883029026617617271457967495322357131138346799) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_b31469c3a5edf322
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G021082E0AtanH4 = N3.frac (13276221963106971326424911) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_ef4a33515414c063
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-2440228072661066149225 : Int) * (13276221963106971326424911 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-32397009533253040699048638773813798400883343975 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G021082E0AtanDown ^ 2)) * q11EdgeS001G021082E0AtanH4) = N3.frac (-32397009533253040699048638773813798400883343975) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-32397009533253040699048638773813798400883343975 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144461883029026617617271457967495322357131138346799 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G021082E0AtanDown ^ 2)) * q11EdgeS001G021082E0AtanH4)) = N3.frac (144461883029026617617271457967495322357131138346799) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144461883029026617617271457967495322357131138346799 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144461883029026617617271457967495322357131138346799 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G021082E0AtanDown ^ 2)) * q11EdgeS001G021082E0AtanH4)) = q11EdgeS001G021082E0AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G021082E0AtanDown ^ 2) 3 2 q11EdgeS001G021082E0AtanH4 q11EdgeS001G021082E0AtanH3 q11EdgeS001G021082E0AtanH4_exact hBridge33
private theorem root158SharedFracBridge_55b29aa2f8f87a31 : q11EdgeS001G021082E0AtanH2 = N3.frac (1222662416179435790381881835170917899784873169579063921363339161758110100893) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G021082E0AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G021082E0AtanH2_exact : hsum (-q11EdgeS001G021082E0AtanDown ^ 2) 2 4 = q11EdgeS001G021082E0AtanH2 := by
  have hBridge1 : q11EdgeS001G021082E0AtanDown = N3.frac (49398664685) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (49398664685 : Int) * (49398664685 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2440228072661066149225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G021082E0AtanDown * q11EdgeS001G021082E0AtanDown) = N3.frac (2440228072661066149225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G021082E0AtanDown ^ 2) = (q11EdgeS001G021082E0AtanDown * q11EdgeS001G021082E0AtanDown) := pow_two q11EdgeS001G021082E0AtanDown
  have hBridge8 : (q11EdgeS001G021082E0AtanDown ^ 2) = N3.frac (2440228072661066149225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G021082E0AtanDown ^ 2)) = N3.frac (-2440228072661066149225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2440228072661066149225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G021082E0AtanH2 = N3.frac (1222662416179435790381881835170917899784873169579063921363339161758110100893) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_55b29aa2f8f87a31
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G021082E0AtanH3 = N3.frac (144461883029026617617271457967495322357131138346799) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_b31469c3a5edf322
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-2440228072661066149225 : Int) * (144461883029026617617271457967495322357131138346799 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-352519942396910003868666568784926336714634191148003322986787147535080775 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G021082E0AtanDown ^ 2)) * q11EdgeS001G021082E0AtanH3) = N3.frac (-352519942396910003868666568784926336714634191148003322986787147535080775) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-352519942396910003868666568784926336714634191148003322986787147535080775 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1222662416179435790381881835170917899784873169579063921363339161758110100893 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G021082E0AtanDown ^ 2)) * q11EdgeS001G021082E0AtanH3)) = N3.frac (1222662416179435790381881835170917899784873169579063921363339161758110100893) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1222662416179435790381881835170917899784873169579063921363339161758110100893 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1222662416179435790381881835170917899784873169579063921363339161758110100893 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G021082E0AtanDown ^ 2)) * q11EdgeS001G021082E0AtanH3)) = q11EdgeS001G021082E0AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G021082E0AtanDown ^ 2) 2 3 q11EdgeS001G021082E0AtanH3 q11EdgeS001G021082E0AtanH2 q11EdgeS001G021082E0AtanH3_exact hBridge33
private theorem root158SharedFracBridge_5887f4026fb89119 : q11EdgeS001G021082E0AtanH1 = N3.frac (492816290267460495645234564203376169334415195637369618104464236819961780660604582236582859733597471) (((693 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G021082E0AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G021082E0AtanH1_exact : hsum (-q11EdgeS001G021082E0AtanDown ^ 2) 1 5 = q11EdgeS001G021082E0AtanH1 := by
  have hBridge1 : q11EdgeS001G021082E0AtanDown = N3.frac (49398664685) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (49398664685 : Int) * (49398664685 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2440228072661066149225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G021082E0AtanDown * q11EdgeS001G021082E0AtanDown) = N3.frac (2440228072661066149225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G021082E0AtanDown ^ 2) = (q11EdgeS001G021082E0AtanDown * q11EdgeS001G021082E0AtanDown) := pow_two q11EdgeS001G021082E0AtanDown
  have hBridge8 : (q11EdgeS001G021082E0AtanDown ^ 2) = N3.frac (2440228072661066149225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G021082E0AtanDown ^ 2)) = N3.frac (-2440228072661066149225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2440228072661066149225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G021082E0AtanH1 = N3.frac (492816290267460495645234564203376169334415195637369618104464236819961780660604582236582859733597471) (((693 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_5887f4026fb89119
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G021082E0AtanH2 = N3.frac (1222662416179435790381881835170917899784873169579063921363339161758110100893) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_55b29aa2f8f87a31
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-2440228072661066149225 : Int) * (1222662416179435790381881835170917899784873169579063921363339161758110100893 : Int) * (((693 * 2 ^ 320 : Nat) : Int) : Int) = (-596715030269733388015449921790369138809549027017171753302374586970975994723384818721382348751585 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G021082E0AtanDown ^ 2)) * q11EdgeS001G021082E0AtanH2) = N3.frac (-596715030269733388015449921790369138809549027017171753302374586970975994723384818721382348751585) (((693 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 320 : Nat) : Int) + (-596715030269733388015449921790369138809549027017171753302374586970975994723384818721382348751585 : Int) * 3) * (((693 * 2 ^ 320 : Nat) : Int) : Int) = (492816290267460495645234564203376169334415195637369618104464236819961780660604582236582859733597471 : Int) * 3 * ((693 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G021082E0AtanDown ^ 2)) * q11EdgeS001G021082E0AtanH2)) = N3.frac (492816290267460495645234564203376169334415195637369618104464236819961780660604582236582859733597471) (((693 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (492816290267460495645234564203376169334415195637369618104464236819961780660604582236582859733597471 : Int) * ((693 * 2 ^ 320 : Nat) : Int) = (492816290267460495645234564203376169334415195637369618104464236819961780660604582236582859733597471 : Int) * ((693 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G021082E0AtanDown ^ 2)) * q11EdgeS001G021082E0AtanH2)) = q11EdgeS001G021082E0AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G021082E0AtanDown ^ 2) 1 4 q11EdgeS001G021082E0AtanH2 q11EdgeS001G021082E0AtanH1 q11EdgeS001G021082E0AtanH2_exact hBridge33
private theorem root158SharedFracBridge_ca192b61d46fa87f : q11EdgeS001G021082E0AtanH0 = N3.frac (1788296581368052310974644991106317458969820652000548179732661180070512348293719533278325707835620026525791764675603844299593) (((693 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G021082E0AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G021082E0AtanH0_exact : hsum (-q11EdgeS001G021082E0AtanDown ^ 2) 0 6 = q11EdgeS001G021082E0AtanH0 := by
  have hBridge1 : q11EdgeS001G021082E0AtanDown = N3.frac (49398664685) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (49398664685 : Int) * (49398664685 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2440228072661066149225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G021082E0AtanDown * q11EdgeS001G021082E0AtanDown) = N3.frac (2440228072661066149225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G021082E0AtanDown ^ 2) = (q11EdgeS001G021082E0AtanDown * q11EdgeS001G021082E0AtanDown) := pow_two q11EdgeS001G021082E0AtanDown
  have hBridge8 : (q11EdgeS001G021082E0AtanDown ^ 2) = N3.frac (2440228072661066149225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G021082E0AtanDown ^ 2)) = N3.frac (-2440228072661066149225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2440228072661066149225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G021082E0AtanH0 = N3.frac (1788296581368052310974644991106317458969820652000548179732661180070512348293719533278325707835620026525791764675603844299593) (((693 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_ca192b61d46fa87f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G021082E0AtanH1 = N3.frac (492816290267460495645234564203376169334415195637369618104464236819961780660604582236582859733597471) (((693 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_5887f4026fb89119
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-2440228072661066149225 : Int) * (492816290267460495645234564203376169334415195637369618104464236819961780660604582236582859733597471 : Int) * (((693 * 2 ^ 400 : Nat) : Int) : Int) = (-1202584146175341656906995091769769940665462430103714658985754012156453763951414600018521987515490659289133501510168609975 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G021082E0AtanDown ^ 2)) * q11EdgeS001G021082E0AtanH1) = N3.frac (-1202584146175341656906995091769769940665462430103714658985754012156453763951414600018521987515490659289133501510168609975) (((693 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 400 : Nat) : Int) + (-1202584146175341656906995091769769940665462430103714658985754012156453763951414600018521987515490659289133501510168609975 : Int) * 1) * (((693 * 2 ^ 400 : Nat) : Int) : Int) = (1788296581368052310974644991106317458969820652000548179732661180070512348293719533278325707835620026525791764675603844299593 : Int) * 1 * ((693 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G021082E0AtanDown ^ 2)) * q11EdgeS001G021082E0AtanH1)) = N3.frac (1788296581368052310974644991106317458969820652000548179732661180070512348293719533278325707835620026525791764675603844299593) (((693 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (1788296581368052310974644991106317458969820652000548179732661180070512348293719533278325707835620026525791764675603844299593 : Int) * ((693 * 2 ^ 400 : Nat) : Int) = (1788296581368052310974644991106317458969820652000548179732661180070512348293719533278325707835620026525791764675603844299593 : Int) * ((693 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G021082E0AtanDown ^ 2)) * q11EdgeS001G021082E0AtanH1)) = q11EdgeS001G021082E0AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G021082E0AtanDown ^ 2) 0 5 q11EdgeS001G021082E0AtanH1 q11EdgeS001G021082E0AtanH0 q11EdgeS001G021082E0AtanH1_exact hBridge33
theorem q11EdgeS001G021082E0AtanP0_exact : (q11EdgeS001G021082E0AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G021082E0AtanP0 := by
  have hBridge1 : q11EdgeS001G021082E0AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G021082E0AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_1254c4fe8f5607ea : q11EdgeS001G021082E0AtanP1 = N3.frac (2440228072661066149225) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G021082E0AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G021082E0AtanP1_exact : (q11EdgeS001G021082E0AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G021082E0AtanP1 := by
  have hBridge1 : q11EdgeS001G021082E0AtanP1 = N3.frac (2440228072661066149225) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_1254c4fe8f5607ea
  have hBridge2 : q11EdgeS001G021082E0AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G021082E0AtanDown = N3.frac (49398664685) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (49398664685 : Int) * (49398664685 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2440228072661066149225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G021082E0AtanDown * q11EdgeS001G021082E0AtanDown) = N3.frac (2440228072661066149225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G021082E0AtanDown ^ 2) = (q11EdgeS001G021082E0AtanDown * q11EdgeS001G021082E0AtanDown) := pow_two q11EdgeS001G021082E0AtanDown
  have hBridge10 : (q11EdgeS001G021082E0AtanDown ^ 2) = N3.frac (2440228072661066149225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (2440228072661066149225 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2440228072661066149225 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G021082E0AtanP0 * (q11EdgeS001G021082E0AtanDown ^ 2)) = N3.frac (2440228072661066149225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2440228072661066149225 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (2440228072661066149225 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G021082E0AtanP0 * (q11EdgeS001G021082E0AtanDown ^ 2)) = q11EdgeS001G021082E0AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G021082E0AtanDown ^ 2) 0 q11EdgeS001G021082E0AtanP0 q11EdgeS001G021082E0AtanP1 q11EdgeS001G021082E0AtanP0_exact hBridge19
private theorem root158SharedFracBridge_f9604033dd46fb43 : q11EdgeS001G021082E0AtanP2 = N3.frac (5954713046603141534012580542051169968100625) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G021082E0AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G021082E0AtanP2_exact : (q11EdgeS001G021082E0AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G021082E0AtanP2 := by
  have hBridge1 : q11EdgeS001G021082E0AtanP2 = N3.frac (5954713046603141534012580542051169968100625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_f9604033dd46fb43
  have hBridge2 : q11EdgeS001G021082E0AtanP1 = N3.frac (2440228072661066149225) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_1254c4fe8f5607ea
  have hBridge3 : q11EdgeS001G021082E0AtanDown = N3.frac (49398664685) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (49398664685 : Int) * (49398664685 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2440228072661066149225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G021082E0AtanDown * q11EdgeS001G021082E0AtanDown) = N3.frac (2440228072661066149225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G021082E0AtanDown ^ 2) = (q11EdgeS001G021082E0AtanDown * q11EdgeS001G021082E0AtanDown) := pow_two q11EdgeS001G021082E0AtanDown
  have hBridge10 : (q11EdgeS001G021082E0AtanDown ^ 2) = N3.frac (2440228072661066149225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2440228072661066149225 : Int) * (2440228072661066149225 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (5954713046603141534012580542051169968100625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G021082E0AtanP1 * (q11EdgeS001G021082E0AtanDown ^ 2)) = N3.frac (5954713046603141534012580542051169968100625) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5954713046603141534012580542051169968100625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (5954713046603141534012580542051169968100625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G021082E0AtanP1 * (q11EdgeS001G021082E0AtanDown ^ 2)) = q11EdgeS001G021082E0AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G021082E0AtanDown ^ 2) 1 q11EdgeS001G021082E0AtanP1 q11EdgeS001G021082E0AtanP2 q11EdgeS001G021082E0AtanP1_exact hBridge19
private theorem root158SharedFracBridge_53e13c0f270684b0 : q11EdgeS001G021082E0AtanP3 = N3.frac (14530857940962089438144448580551597398241419759463246256065765625) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G021082E0AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G021082E0AtanP3_exact : (q11EdgeS001G021082E0AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G021082E0AtanP3 := by
  have hBridge1 : q11EdgeS001G021082E0AtanP3 = N3.frac (14530857940962089438144448580551597398241419759463246256065765625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_53e13c0f270684b0
  have hBridge2 : q11EdgeS001G021082E0AtanP2 = N3.frac (5954713046603141534012580542051169968100625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_f9604033dd46fb43
  have hBridge3 : q11EdgeS001G021082E0AtanDown = N3.frac (49398664685) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (49398664685 : Int) * (49398664685 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2440228072661066149225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G021082E0AtanDown * q11EdgeS001G021082E0AtanDown) = N3.frac (2440228072661066149225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G021082E0AtanDown ^ 2) = (q11EdgeS001G021082E0AtanDown * q11EdgeS001G021082E0AtanDown) := pow_two q11EdgeS001G021082E0AtanDown
  have hBridge10 : (q11EdgeS001G021082E0AtanDown ^ 2) = N3.frac (2440228072661066149225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (5954713046603141534012580542051169968100625 : Int) * (2440228072661066149225 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (14530857940962089438144448580551597398241419759463246256065765625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G021082E0AtanP2 * (q11EdgeS001G021082E0AtanDown ^ 2)) = N3.frac (14530857940962089438144448580551597398241419759463246256065765625) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (14530857940962089438144448580551597398241419759463246256065765625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (14530857940962089438144448580551597398241419759463246256065765625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G021082E0AtanP2 * (q11EdgeS001G021082E0AtanDown ^ 2)) = q11EdgeS001G021082E0AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G021082E0AtanDown ^ 2) 2 q11EdgeS001G021082E0AtanP2 q11EdgeS001G021082E0AtanP3 q11EdgeS001G021082E0AtanP2_exact hBridge19
private theorem root158SharedFracBridge_53542719d3e8a812 : q11EdgeS001G021082E0AtanP4 = N3.frac (35458607467385667638702111873806755668087137648655685313585775511712918980070125390625) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G021082E0AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G021082E0AtanP4_exact : (q11EdgeS001G021082E0AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G021082E0AtanP4 := by
  have hBridge1 : q11EdgeS001G021082E0AtanP4 = N3.frac (35458607467385667638702111873806755668087137648655685313585775511712918980070125390625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_53542719d3e8a812
  have hBridge2 : q11EdgeS001G021082E0AtanP3 = N3.frac (14530857940962089438144448580551597398241419759463246256065765625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_53e13c0f270684b0
  have hBridge3 : q11EdgeS001G021082E0AtanDown = N3.frac (49398664685) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (49398664685 : Int) * (49398664685 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2440228072661066149225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G021082E0AtanDown * q11EdgeS001G021082E0AtanDown) = N3.frac (2440228072661066149225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G021082E0AtanDown ^ 2) = (q11EdgeS001G021082E0AtanDown * q11EdgeS001G021082E0AtanDown) := pow_two q11EdgeS001G021082E0AtanDown
  have hBridge10 : (q11EdgeS001G021082E0AtanDown ^ 2) = N3.frac (2440228072661066149225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (14530857940962089438144448580551597398241419759463246256065765625 : Int) * (2440228072661066149225 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (35458607467385667638702111873806755668087137648655685313585775511712918980070125390625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G021082E0AtanP3 * (q11EdgeS001G021082E0AtanDown ^ 2)) = N3.frac (35458607467385667638702111873806755668087137648655685313585775511712918980070125390625) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (35458607467385667638702111873806755668087137648655685313585775511712918980070125390625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (35458607467385667638702111873806755668087137648655685313585775511712918980070125390625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G021082E0AtanP3 * (q11EdgeS001G021082E0AtanDown ^ 2)) = q11EdgeS001G021082E0AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G021082E0AtanDown ^ 2) 3 q11EdgeS001G021082E0AtanP3 q11EdgeS001G021082E0AtanP4 q11EdgeS001G021082E0AtanP3_exact hBridge19
private theorem root158SharedFracBridge_479c113bd0780c5e : q11EdgeS001G021082E0AtanP5 = N3.frac (86527089359383815717768320124020270357803928943670482671759467271727564894492091740602462937443367666015625) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G021082E0AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G021082E0AtanP5_exact : (q11EdgeS001G021082E0AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G021082E0AtanP5 := by
  have hBridge1 : q11EdgeS001G021082E0AtanP5 = N3.frac (86527089359383815717768320124020270357803928943670482671759467271727564894492091740602462937443367666015625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_479c113bd0780c5e
  have hBridge2 : q11EdgeS001G021082E0AtanP4 = N3.frac (35458607467385667638702111873806755668087137648655685313585775511712918980070125390625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_53542719d3e8a812
  have hBridge3 : q11EdgeS001G021082E0AtanDown = N3.frac (49398664685) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (49398664685 : Int) * (49398664685 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2440228072661066149225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G021082E0AtanDown * q11EdgeS001G021082E0AtanDown) = N3.frac (2440228072661066149225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G021082E0AtanDown ^ 2) = (q11EdgeS001G021082E0AtanDown * q11EdgeS001G021082E0AtanDown) := pow_two q11EdgeS001G021082E0AtanDown
  have hBridge10 : (q11EdgeS001G021082E0AtanDown ^ 2) = N3.frac (2440228072661066149225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (35458607467385667638702111873806755668087137648655685313585775511712918980070125390625 : Int) * (2440228072661066149225 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (86527089359383815717768320124020270357803928943670482671759467271727564894492091740602462937443367666015625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G021082E0AtanP4 * (q11EdgeS001G021082E0AtanDown ^ 2)) = N3.frac (86527089359383815717768320124020270357803928943670482671759467271727564894492091740602462937443367666015625) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (86527089359383815717768320124020270357803928943670482671759467271727564894492091740602462937443367666015625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (86527089359383815717768320124020270357803928943670482671759467271727564894492091740602462937443367666015625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G021082E0AtanP4 * (q11EdgeS001G021082E0AtanDown ^ 2)) = q11EdgeS001G021082E0AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G021082E0AtanDown ^ 2) 4 q11EdgeS001G021082E0AtanP4 q11EdgeS001G021082E0AtanP5 q11EdgeS001G021082E0AtanP4_exact hBridge19
private theorem root158SharedFracBridge_37ad36da39cb6153 : q11EdgeS001G021082E0AtanP6 = N3.frac (211145832500421013503428415134248918019225786231514874767784781585351976476499678485505652751464383444434917645113825117431640625) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS001G021082E0AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G021082E0AtanP6_exact : (q11EdgeS001G021082E0AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G021082E0AtanP6 := by
  have hBridge1 : q11EdgeS001G021082E0AtanP6 = N3.frac (211145832500421013503428415134248918019225786231514874767784781585351976476499678485505652751464383444434917645113825117431640625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_37ad36da39cb6153
  have hBridge2 : q11EdgeS001G021082E0AtanP5 = N3.frac (86527089359383815717768320124020270357803928943670482671759467271727564894492091740602462937443367666015625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_479c113bd0780c5e
  have hBridge3 : q11EdgeS001G021082E0AtanDown = N3.frac (49398664685) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (49398664685 : Int) * (49398664685 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2440228072661066149225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G021082E0AtanDown * q11EdgeS001G021082E0AtanDown) = N3.frac (2440228072661066149225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G021082E0AtanDown ^ 2) = (q11EdgeS001G021082E0AtanDown * q11EdgeS001G021082E0AtanDown) := pow_two q11EdgeS001G021082E0AtanDown
  have hBridge10 : (q11EdgeS001G021082E0AtanDown ^ 2) = N3.frac (2440228072661066149225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (86527089359383815717768320124020270357803928943670482671759467271727564894492091740602462937443367666015625 : Int) * (2440228072661066149225 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (211145832500421013503428415134248918019225786231514874767784781585351976476499678485505652751464383444434917645113825117431640625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G021082E0AtanP5 * (q11EdgeS001G021082E0AtanDown ^ 2)) = N3.frac (211145832500421013503428415134248918019225786231514874767784781585351976476499678485505652751464383444434917645113825117431640625) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (211145832500421013503428415134248918019225786231514874767784781585351976476499678485505652751464383444434917645113825117431640625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (211145832500421013503428415134248918019225786231514874767784781585351976476499678485505652751464383444434917645113825117431640625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G021082E0AtanP5 * (q11EdgeS001G021082E0AtanDown ^ 2)) = q11EdgeS001G021082E0AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G021082E0AtanDown ^ 2) 5 q11EdgeS001G021082E0AtanP5 q11EdgeS001G021082E0AtanP6 q11EdgeS001G021082E0AtanP5_exact hBridge19
def q11EdgeS001G021082E0AtanSeries : QI := ⟨((1388346153084793529858143916855941679295580092071930711668399419744300205296818106315971531188705466076259666847751423038080891674139960802890740584763368292415 : Rat) / (9009 * 2 ^ 520)), ((1388346153112917377004367231410791744332619012005609635265991695177935356791667865083139080879526248180660754913038798462335118854207850044144048757392912269249 : Rat) / (9009 * 2 ^ 520))⟩
def q11EdgeS001G021082E0AtanShifted : QI := ⟨((1388346153084793529858143916855941679295580092071930711668399419744300205296818106315971531188705466076259666847751423038080891674139960802890740584763368292415 : Rat) / (9009 * 2 ^ 520)), ((1388346153112917377004367231410791744332619012005609635265991695177935356791667865083139080879526248180660754913038798462335118854207850044144048757392912269249 : Rat) / (9009 * 2 ^ 520))⟩
def q11EdgeS001G021082E0AtanPositive : QI := ⟨((4499871588841578548496466052289427219430337416896568108507298163105792718252285726078825387911909857822830822380257684153200712280807517366700595937261903292765492094622561807 : Rat) / (859165191650390625 * 2 ^ 520)), ((4499871588844260647581399878722145660663277974441370736293318740725451450435545362197397045668609848146692081609162883741855266967676424996323473835225728717637194150762187249 : Rat) / (859165191650390625 * 2 ^ 520))⟩
def q11EdgeS001G021082E0AtanValue : QI := ⟨((1677743358519 : Rat) / 1099511627776), ((1677743358521 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_90a4a09b8db6b56e : q11EdgeS001G021082E0AtanSeries.lo = N3.frac (1388346153084793529858143916855941679295580092071930711668399419744300205296818106315971531188705466076259666847751423038080891674139960802890740584763368292415) (((9009 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G021082E0AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_f2df771b5d2c75f1 : q11EdgeS001G021082E0AtanSeries.hi = N3.frac (1388346153112917377004367231410791744332619012005609635265991695177935356791667865083139080879526248180660754913038798462335118854207850044144048757392912269249) (((9009 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G021082E0AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G021082E0AtanSeries_exact : atser q11EdgeS001G021082E0AtanRatio = q11EdgeS001G021082E0AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G021082E0AtanRatio q11EdgeS001G021082E0AtanDown q11EdgeS001G021082E0AtanUp q11EdgeS001G021082E0AtanH0 q11EdgeS001G021082E0AtanP6 q11EdgeS001G021082E0AtanSeries
    q11EdgeS001G021082E0AtanDown_exact q11EdgeS001G021082E0AtanUp_exact q11EdgeS001G021082E0AtanH0_exact q11EdgeS001G021082E0AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G021082E0AtanDown = N3.frac (49398664685) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G021082E0AtanUp = N3.frac (24699332343) (549755813888) := rfl
  have hBridge6 : q11EdgeS001G021082E0AtanH0 = N3.frac (1788296581368052310974644991106317458969820652000548179732661180070512348293719533278325707835620026525791764675603844299593) (((693 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_ca192b61d46fa87f
  have hBridge7 : q11EdgeS001G021082E0AtanP6 = N3.frac (211145832500421013503428415134248918019225786231514874767784781585351976476499678485505652751464383444434917645113825117431640625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_37ad36da39cb6153
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (49398664685 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 49398664685 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS001G021082E0AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt14 : (((693 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt15 : (49398664685 : Int) * (1788296581368052310974644991106317458969820652000548179732661180070512348293719533278325707835620026525791764675603844299593 : Int) * (((693 * 2 ^ 440 : Nat) : Int) : Int) = (88339463180332234681375833452575783340811415922763153966800842577019644149513383115850710419587070789418392887344582104452543288973205 : Int) * 1099511627776 * ((693 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G021082E0AtanDown * q11EdgeS001G021082E0AtanH0) = N3.frac (88339463180332234681375833452575783340811415922763153966800842577019644149513383115850710419587070789418392887344582104452543288973205) (((693 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (49398664685 : Int) * (211145832500421013503428415134248918019225786231514874767784781585351976476499678485505652751464383444434917645113825117431640625 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (10430322179323472767383717377117741560555788997356093078243567665780764993664615400015802372941636720491905826056567675633736363643798828125 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS001G021082E0AtanDown * q11EdgeS001G021082E0AtanP6) = N3.frac (10430322179323472767383717377117741560555788997356093078243567665780764993664615400015802372941636720491905826056567675633736363643798828125) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (10430322179323472767383717377117741560555788997356093078243567665780764993664615400015802372941636720491905826056567675633736363643798828125 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (10430322179323472767383717377117741560555788997356093078243567665780764993664615400015802372941636720491905826056567675633736363643798828125 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS001G021082E0AtanDown * q11EdgeS001G021082E0AtanP6) / (13 : Rat)) = N3.frac (10430322179323472767383717377117741560555788997356093078243567665780764993664615400015802372941636720491905826056567675633736363643798828125) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((693 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt32 : ((88339463180332234681375833452575783340811415922763153966800842577019644149513383115850710419587070789418392887344582104452543288973205 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (10430322179323472767383717377117741560555788997356093078243567665780764993664615400015802372941636720491905826056567675633736363643798828125 : Int) * ((693 * 2 ^ 440 : Nat) : Int)) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (1388346153084793529858143916855941679295580092071930711668399419744300205296818106315971531188705466076259666847751423038080891674139960802890740584763368292415 : Int) * ((693 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS001G021082E0AtanDown * q11EdgeS001G021082E0AtanH0) - ((q11EdgeS001G021082E0AtanDown * q11EdgeS001G021082E0AtanP6) / (13 : Rat))) = N3.frac (1388346153084793529858143916855941679295580092071930711668399419744300205296818106315971531188705466076259666847751423038080891674139960802890740584763368292415) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((693 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt37 : ((88339463180332234681375833452575783340811415922763153966800842577019644149513383115850710419587070789418392887344582104452543288973205 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (10430322179323472767383717377117741560555788997356093078243567665780764993664615400015802372941636720491905826056567675633736363643798828125 : Int) * ((693 * 2 ^ 440 : Nat) : Int)) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (1388346153084793544314570457398274934889412376757120514598722970079845211742402891088111812407862410498161755744859917639862366588542759231249340595068544073665 : Int) * ((693 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS001G021082E0AtanDown * q11EdgeS001G021082E0AtanH0) + ((q11EdgeS001G021082E0AtanDown * q11EdgeS001G021082E0AtanP6) / (13 : Rat))) = N3.frac (1388346153084793544314570457398274934889412376757120514598722970079845211742402891088111812407862410498161755744859917639862366588542759231249340595068544073665) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((24699332343 : Int) * 1099511627776 - (49398664685 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS001G021082E0AtanUp - q11EdgeS001G021082E0AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt47 : ((1388346153084793544314570457398274934889412376757120514598722970079845211742402891088111812407862410498161755744859917639862366588542759231249340595068544073665 : Int) * 1099511627776 + (1 : Int) * ((9009 * 2 ^ 520 : Nat) : Int)) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (1388346153112917377004367231410791744332619012005609635265991695177935356791667865083139080879526248180660754913038798462335118854207850044144048757392912269249 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS001G021082E0AtanDown * q11EdgeS001G021082E0AtanH0) + ((q11EdgeS001G021082E0AtanDown * q11EdgeS001G021082E0AtanP6) / (13 : Rat))) + (q11EdgeS001G021082E0AtanUp - q11EdgeS001G021082E0AtanDown)) = N3.frac (1388346153112917377004367231410791744332619012005609635265991695177935356791667865083139080879526248180660754913038798462335118854207850044144048757392912269249) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS001G021082E0AtanSeries.lo = N3.frac (1388346153084793529858143916855941679295580092071930711668399419744300205296818106315971531188705466076259666847751423038080891674139960802890740584763368292415) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_90a4a09b8db6b56e
  have hBridge52 : q11EdgeS001G021082E0AtanSeries.hi = N3.frac (1388346153112917377004367231410791744332619012005609635265991695177935356791667865083139080879526248180660754913038798462335118854207850044144048757392912269249) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f2df771b5d2c75f1
  have hInt53 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt54 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt55 : (1388346153084793529858143916855941679295580092071930711668399419744300205296818106315971531188705466076259666847751423038080891674139960802890740584763368292415 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) = (1388346153084793529858143916855941679295580092071930711668399419744300205296818106315971531188705466076259666847751423038080891674139960802890740584763368292415 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS001G021082E0AtanDown * q11EdgeS001G021082E0AtanH0) - ((q11EdgeS001G021082E0AtanDown * q11EdgeS001G021082E0AtanP6) / (13 : Rat))) = q11EdgeS001G021082E0AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt58 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt59 : (1388346153112917377004367231410791744332619012005609635265991695177935356791667865083139080879526248180660754913038798462335118854207850044144048757392912269249 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) = (1388346153112917377004367231410791744332619012005609635265991695177935356791667865083139080879526248180660754913038798462335118854207850044144048757392912269249 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS001G021082E0AtanDown * q11EdgeS001G021082E0AtanH0) + ((q11EdgeS001G021082E0AtanDown * q11EdgeS001G021082E0AtanP6) / (13 : Rat))) + (q11EdgeS001G021082E0AtanUp - q11EdgeS001G021082E0AtanDown)) = q11EdgeS001G021082E0AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_19b5ce33e4bcbc3b : q11EdgeS001G021082E0AtanShifted.lo = N3.frac (1388346153084793529858143916855941679295580092071930711668399419744300205296818106315971531188705466076259666847751423038080891674139960802890740584763368292415) (((9009 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G021082E0AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_0d414fba79a8ea12 : q11EdgeS001G021082E0AtanShifted.hi = N3.frac (1388346153112917377004367231410791744332619012005609635265991695177935356791667865083139080879526248180660754913038798462335118854207850044144048757392912269249) (((9009 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G021082E0AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G021082E0AtanShifted_exact : atanS q11EdgeS001G021082E0AtanReduced = q11EdgeS001G021082E0AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G021082E0AtanReduced q11EdgeS001G021082E0AtanRatio q11EdgeS001G021082E0AtanIndex q11EdgeS001G021082E0AtanSeries q11EdgeS001G021082E0AtanShifted
    q11EdgeS001G021082E0AtanIndex_exact q11EdgeS001G021082E0AtanRatio_exact q11EdgeS001G021082E0AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G021082E0AtanSeries.lo = N3.frac (1388346153084793529858143916855941679295580092071930711668399419744300205296818106315971531188705466076259666847751423038080891674139960802890740584763368292415) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_90a4a09b8db6b56e
  have hBridge5 : q11EdgeS001G021082E0AtanSeries.hi = N3.frac (1388346153112917377004367231410791744332619012005609635265991695177935356791667865083139080879526248180660754913038798462335118854207850044144048757392912269249) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f2df771b5d2c75f1
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt8 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt9 : ((0 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) + (1388346153084793529858143916855941679295580092071930711668399419744300205296818106315971531188705466076259666847751423038080891674139960802890740584763368292415 : Int) * 1) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (1388346153084793529858143916855941679295580092071930711668399419744300205296818106315971531188705466076259666847751423038080891674139960802890740584763368292415 : Int) * 1 * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS001G021082E0AtanSeries.lo) = N3.frac (1388346153084793529858143916855941679295580092071930711668399419744300205296818106315971531188705466076259666847751423038080891674139960802890740584763368292415) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt13 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt14 : ((0 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) + (1388346153112917377004367231410791744332619012005609635265991695177935356791667865083139080879526248180660754913038798462335118854207850044144048757392912269249 : Int) * 1) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (1388346153112917377004367231410791744332619012005609635265991695177935356791667865083139080879526248180660754913038798462335118854207850044144048757392912269249 : Int) * 1 * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS001G021082E0AtanSeries.hi) = N3.frac (1388346153112917377004367231410791744332619012005609635265991695177935356791667865083139080879526248180660754913038798462335118854207850044144048757392912269249) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS001G021082E0AtanShifted.lo = N3.frac (1388346153084793529858143916855941679295580092071930711668399419744300205296818106315971531188705466076259666847751423038080891674139960802890740584763368292415) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_19b5ce33e4bcbc3b
  have hBridge17 : q11EdgeS001G021082E0AtanShifted.hi = N3.frac (1388346153112917377004367231410791744332619012005609635265991695177935356791667865083139080879526248180660754913038798462335118854207850044144048757392912269249) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0d414fba79a8ea12
  have hInt18 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt19 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt20 : (1388346153084793529858143916855941679295580092071930711668399419744300205296818106315971531188705466076259666847751423038080891674139960802890740584763368292415 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) = (1388346153084793529858143916855941679295580092071930711668399419744300205296818106315971531188705466076259666847751423038080891674139960802890740584763368292415 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS001G021082E0AtanSeries.lo) = q11EdgeS001G021082E0AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt23 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt24 : (1388346153112917377004367231410791744332619012005609635265991695177935356791667865083139080879526248180660754913038798462335118854207850044144048757392912269249 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) = (1388346153112917377004367231410791744332619012005609635265991695177935356791667865083139080879526248180660754913038798462335118854207850044144048757392912269249 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS001G021082E0AtanSeries.hi) = q11EdgeS001G021082E0AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS001G021082E0AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_f2646f8f5187bc0a : q11EdgeS001G021082E0AtanPositive.lo = N3.frac (4499871588841578548496466052289427219430337416896568108507298163105792718252285726078825387911909857822830822380257684153200712280807517366700595937261903292765492094622561807) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G021082E0AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_5b356b1906ffbe44 : q11EdgeS001G021082E0AtanPositive.hi = N3.frac (4499871588844260647581399878722145660663277974441370736293318740725451450435545362197397045668609848146692081609162883741855266967676424996323473835225728717637194150762187249) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G021082E0AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G021082E0AtanPositive_exact : atanP q11EdgeS001G021082E0AtanMagnitude = q11EdgeS001G021082E0AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G021082E0AtanMagnitude q11EdgeS001G021082E0AtanReduced q11EdgeS001G021082E0AtanShifted q11EdgeS001G021082E0AtanPositive
    q11EdgeS001G021082E0AtanReduced_exact q11EdgeS001G021082E0AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G021082E0AtanMagnitude = N3.frac (19248522468778982441) (864794226000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (864794226000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 864794225999999999 rfl
  have hInt7 : (1 : Int) * 864794226000000000 < (19248522468778982441 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 18383728242778982440 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G021082E0AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS001G021082E0AtanShifted.lo = N3.frac (1388346153084793529858143916855941679295580092071930711668399419744300205296818106315971531188705466076259666847751423038080891674139960802890740584763368292415) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_19b5ce33e4bcbc3b
  have hBridge24 : q11EdgeS001G021082E0AtanShifted.hi = N3.frac (1388346153112917377004367231410791744332619012005609635265991695177935356791667865083139080879526248180660754913038798462335118854207850044144048757392912269249) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0d414fba79a8ea12
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt32 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) - (1388346153112917377004367231410791744332619012005609635265991695177935356791667865083139080879526248180660754913038798462335118854207850044144048757392912269249 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4499871588841578548496466052289427219430337416896568108507298163105792718252285726078825387911909857822830822380257684153200712280807517366700595937261903292765492094622561807 : Int) * 100000000000000000000 * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G021082E0AtanShifted.hi) = N3.frac (4499871588841578548496466052289427219430337416896568108507298163105792718252285726078825387911909857822830822380257684153200712280807517366700595937261903292765492094622561807) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt42 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) - (1388346153084793529858143916855941679295580092071930711668399419744300205296818106315971531188705466076259666847751423038080891674139960802890740584763368292415 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4499871588844260647581399878722145660663277974441370736293318740725451450435545362197397045668609848146692081609162883741855266967676424996323473835225728717637194150762187249 : Int) * 200000000000000000000 * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G021082E0AtanShifted.lo) = N3.frac (4499871588844260647581399878722145660663277974441370736293318740725451450435545362197397045668609848146692081609162883741855266967676424996323473835225728717637194150762187249) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G021082E0AtanPositive.lo = N3.frac (4499871588841578548496466052289427219430337416896568108507298163105792718252285726078825387911909857822830822380257684153200712280807517366700595937261903292765492094622561807) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f2646f8f5187bc0a
  have hBridge46 : q11EdgeS001G021082E0AtanPositive.hi = N3.frac (4499871588844260647581399878722145660663277974441370736293318740725451450435545362197397045668609848146692081609162883741855266967676424996323473835225728717637194150762187249) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5b356b1906ffbe44
  have hInt47 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (4499871588841578548496466052289427219430337416896568108507298163105792718252285726078825387911909857822830822380257684153200712280807517366700595937261903292765492094622561807 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4499871588841578548496466052289427219430337416896568108507298163105792718252285726078825387911909857822830822380257684153200712280807517366700595937261903292765492094622561807 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G021082E0AtanShifted.hi) = q11EdgeS001G021082E0AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (4499871588844260647581399878722145660663277974441370736293318740725451450435545362197397045668609848146692081609162883741855266967676424996323473835225728717637194150762187249 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4499871588844260647581399878722145660663277974441370736293318740725451450435545362197397045668609848146692081609162883741855266967676424996323473835225728717637194150762187249 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G021082E0AtanShifted.lo) = q11EdgeS001G021082E0AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G021082E0AtanValue_exact : atanI q11EdgeS001G021082E0AtanArgument = q11EdgeS001G021082E0AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G021082E0AtanArgument q11EdgeS001G021082E0AtanMagnitude q11EdgeS001G021082E0AtanPositive q11EdgeS001G021082E0AtanValue
    q11EdgeS001G021082E0AtanMagnitude_exact q11EdgeS001G021082E0AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G021082E0AtanArgument = N3.frac (19248522468778982441) (864794226000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (864794226000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 864794225999999999 rfl
  have hInt7 : (0 : Int) * 864794226000000000 ≤ (19248522468778982441 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 19248522468778982441 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G021082E0AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G021082E0AtanPositive.lo = N3.frac (4499871588841578548496466052289427219430337416896568108507298163105792718252285726078825387911909857822830822380257684153200712280807517366700595937261903292765492094622561807) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f2646f8f5187bc0a
  have hBridge10 : q11EdgeS001G021082E0AtanPositive.hi = N3.frac (4499871588844260647581399878722145660663277974441370736293318740725451450435545362197397045668609848146692081609162883741855266967676424996323473835225728717637194150762187249) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5b356b1906ffbe44
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1677743358519 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) ≤ (4499871588841578548496466052289427219430337416896568108507298163105792718252285726078825387911909857822830822380257684153200712280807517366700595937261903292765492094622561807 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 565134790564748016122567035014028340585860819884873529270612322978770657197359854240132758262639495210275189434604440728447612103564766347825039650606168000112748749737951232 rfl
  have hInt13 : (4499871588841578548496466052289427219430337416896568108507298163105792718252285726078825387911909857822830822380257684153200712280807517366700595937261903292765492094622561807 : Int) * 1099511627776 < ((1677743358519 : Int)+1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 2383862808088886194572315562857955735646111999395323539574884870539036279983611452254205267913767559966958624295914427243756214318623384253918630854662670399887251250262048767 rfl
  have hBridge14 : (rdn q11EdgeS001G021082E0AtanPositive.lo) = N3.frac (1677743358519) 1099511627776 := root129_rdn_cert (1677743358519 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1677743358521 : Int)-1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) < (4499871588844260647581399878722145660663277974441370736293318740725451450435545362197397045668609848146692081609162883741855266967676424996323473835225728717637194150762187249 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 565136322643225383710193101865913081488823326254408776447843169889204566384554511913777663158374988391699965815820618271886386251012810345980298009917253305878453218101428223 rfl
  have hInt17 : (4499871588844260647581399878722145660663277974441370736293318740725451450435545362197397045668609848146692081609162883741855266967676424996323473835225728717637194150762187249 : Int) * 1099511627776 ≤ (1677743358521 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 2383861276010408826984689496006070994743149493025788292397654023628602370796416794580560363018032066785533847914698249700317440171175340255763372495351585094121546781898571776 rfl
  have hBridge18 : (rup q11EdgeS001G021082E0AtanPositive.hi) = N3.frac (1677743358521) 1099511627776 := root129_rup_cert (1677743358521 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G021082E0AtanValue.lo = N3.frac (1677743358519) (1099511627776) := rfl
  have hBridge20 : q11EdgeS001G021082E0AtanValue.hi = N3.frac (1677743358521) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1677743358519 : Int) * 1099511627776 = (1677743358519 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G021082E0AtanPositive.lo) = q11EdgeS001G021082E0AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1677743358521 : Int) * 1099511627776 = (1677743358521 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G021082E0AtanPositive.hi) = q11EdgeS001G021082E0AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G021082E0 : EV := ⟨⟨((-144306479383 : Rat) / 1099511627776), ((-144306479103 : Rat) / 1099511627776)⟩, ⟨((964024497313 : Rat) / 1099511627776), ((964024497429 : Rat) / 1099511627776)⟩, ⟨((1677743358519 : Rat) / 1099511627776), ((1677743358521 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS001G021082E0AtU_exact : edge q11EdgeS001G021082E0U q11EdgeS001G021082Y = q11EdgeS001G021082E0 := by
  refine q11Edge082_exact q11EdgeS001G021082E0U q11EdgeS001G021082Y q11EdgeS001G021082E0LogArgument q11EdgeS001G021082E0AtanArgument q11EdgeS001G021082E0LogValue q11EdgeS001G021082E0AtanValue q11EdgeS001G021082E0
    q11EdgeS001G021082E0LogArgument_exact q11EdgeS001G021082E0AtanArgument_exact q11EdgeS001G021082E0LogValue_exact q11EdgeS001G021082E0AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G021082E0U = N3.frac (19248522468778982441) (8017826439554045000) := rfl
  have hBridge5 : q11EdgeS001G021082Y = N3.frac (172958845200000) (1603565287910809) := rfl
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
  have hInt17 : 0 < (8017826439554045000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8017826439554044999 rfl
  have hInt18 : (0 : Int) * 8017826439554045000 ≤ (19248522468778982441 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 19248522468778982441 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G021082E0U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1603565287910809 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1603565287910808 rfl
  have hInt22 : (0 : Int) * 1603565287910809 ≤ (172958845200000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 172958845200000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G021082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G021082E0LogValue.lo = N3.frac (964024497313) (549755813888) := rfl
  have hBridge25 : q11EdgeS001G021082E0LogValue.hi = N3.frac (964024497429) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (964024497313 : Int) * (1099511627776 : Int) = (964024497313 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G021082E0LogValue.lo) = N3.frac (964024497313) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (964024497429 : Int) * (1099511627776 : Int) = (964024497429 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G021082E0LogValue.hi) = N3.frac (964024497429) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G021082E0AtanValue.lo = N3.frac (1677743358519) (1099511627776) := rfl
  have hBridge37 : q11EdgeS001G021082E0AtanValue.hi = N3.frac (1677743358521) (1099511627776) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((964024497313 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-135487130463 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G021082E0LogValue.lo) - (1 : Rat)) = N3.frac (-135487130463) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (8017826439554045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (8815693399779518489475153920000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (19248522468778982441 : Int) * (-135487130463 : Int) * (8815693399779518489475153920000 : Int) = (-2607927074947444838296153200183 : Int) * 8017826439554045000 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS001G021082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G021082E0LogValue.lo) - (1 : Rat))) = N3.frac (-2607927074947444838296153200183) (8815693399779518489475153920000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1603565287910809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (13774520937155497639804928 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (172958845200000 : Int) * (1677743358519 : Int) * (13774520937155497639804928 : Int) = (2267035576807936111396875 : Int) * 1603565287910809 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS001G021082Y * q11EdgeS001G021082E0AtanValue.lo) = N3.frac (2267035576807936111396875) (13774520937155497639804928) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (8815693399779518489475153920000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (13774520937155497639804928 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (8815693399779518489475153920000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-2607927074947444838296153200183 : Int) * 13774520937155497639804928 + (2267035576807936111396875 : Int) * 8815693399779518489475153920000) * (8815693399779518489475153920000 : Int) = (-1157024305790365727002153200183 : Int) * 8815693399779518489475153920000 * 13774520937155497639804928 := rfl
  have hBridge57 : ((q11EdgeS001G021082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G021082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS001G021082Y * q11EdgeS001G021082E0AtanValue.lo)) = N3.frac (-1157024305790365727002153200183) (8815693399779518489475153920000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((964024497429 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-135487130347 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G021082E0LogValue.hi) - (1 : Rat)) = N3.frac (-135487130347) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (8017826439554045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (8815693399779518489475153920000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (19248522468778982441 : Int) * (-135487130347 : Int) * (8815693399779518489475153920000 : Int) = (-2607927072714616231917791237027 : Int) * 8017826439554045000 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS001G021082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G021082E0LogValue.hi) - (1 : Rat))) = N3.frac (-2607927072714616231917791237027) (8815693399779518489475153920000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1603565287910809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (13774520937155497639804928 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (172958845200000 : Int) * (1677743358521 : Int) * (13774520937155497639804928 : Int) = (2267035576810638593353125 : Int) * 1603565287910809 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS001G021082Y * q11EdgeS001G021082E0AtanValue.hi) = N3.frac (2267035576810638593353125) (13774520937155497639804928) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (8815693399779518489475153920000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (13774520937155497639804928 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (8815693399779518489475153920000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-2607927072714616231917791237027 : Int) * 13774520937155497639804928 + (2267035576810638593353125 : Int) * 8815693399779518489475153920000) * (8815693399779518489475153920000 : Int) = (-1157024303555807532171791237027 : Int) * 8815693399779518489475153920000 * 13774520937155497639804928 := rfl
  have hBridge77 : ((q11EdgeS001G021082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G021082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS001G021082Y * q11EdgeS001G021082E0AtanValue.hi)) = N3.frac (-1157024303555807532171791237027) (8815693399779518489475153920000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (8815693399779518489475153920000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-144306479383 : Int) * 8815693399779518489475153920000 ≤ (-1157024305790365727002153200183 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6170858932614499857093720276992 rfl
  have hInt80 : (-1157024305790365727002153200183 : Int) * 1099511627776 < ((-144306479383 : Int)+1) * 8815693399779518489475153920000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2644834467165018632381433643007 rfl
  have hBridge81 : (rdn ((q11EdgeS001G021082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G021082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS001G021082Y * q11EdgeS001G021082E0AtanValue.lo))) = N3.frac (-144306479383) 1099511627776 := root129_rdn_cert (-144306479383 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (8815693399779518489475153920000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-144306479103 : Int)-1) * 8815693399779518489475153920000 < (-1157024303555807532171791237027 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3515118552260271590454274818047 rfl
  have hInt84 : (-1157024303555807532171791237027 : Int) * 1099511627776 ≤ (-144306479103 : Int) * 8815693399779518489475153920000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5300574847519246899020879101952 rfl
  have hBridge85 : (rup ((q11EdgeS001G021082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G021082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS001G021082Y * q11EdgeS001G021082E0AtanValue.hi))) = N3.frac (-144306479103) 1099511627776 := root129_rup_cert (-144306479103 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G021082E0.g.lo = N3.frac (-144306479383) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-144306479383 : Int) * 1099511627776 = (-144306479383 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G021082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G021082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS001G021082Y * q11EdgeS001G021082E0AtanValue.lo))) = q11EdgeS001G021082E0.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G021082E0.g.hi = N3.frac (-144306479103) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-144306479103 : Int) * 1099511627776 = (-144306479103 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G021082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G021082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS001G021082Y * q11EdgeS001G021082E0AtanValue.hi))) = q11EdgeS001G021082E0.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G021082E0.l.lo = N3.frac (964024497313) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (964024497313 : Int) * 1099511627776 = (964024497313 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G021082E0LogValue.lo) = q11EdgeS001G021082E0.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G021082E0.l.hi = N3.frac (964024497429) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (964024497429 : Int) * 1099511627776 = (964024497429 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G021082E0LogValue.hi) = q11EdgeS001G021082E0.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G021082E0.a.lo = N3.frac (1677743358519) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1677743358519 : Int) * 1099511627776 = (1677743358519 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS001G021082E0AtanValue.lo = q11EdgeS001G021082E0.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G021082E0.a.hi = N3.frac (1677743358521) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1677743358521 : Int) * 1099511627776 = (1677743358521 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS001G021082E0AtanValue.hi = q11EdgeS001G021082E0.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G021082E0_exact : edge (q11EdgeS001G021082X) q11EdgeS001G021082Y = q11EdgeS001G021082E0 := by
  rw [q11EdgeS001G021082E0U_exact]
  exact q11EdgeS001G021082E0AtU_exact

end Li2Lean.P0.Q11Data
end
