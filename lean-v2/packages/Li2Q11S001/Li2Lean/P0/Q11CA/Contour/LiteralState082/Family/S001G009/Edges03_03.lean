/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S001G009.Coordinates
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
def q11EdgeS001G009082P03U : Rat := ((2225351921665062865599 : Rat) / 1251803506624015911250)
def q11EdgeS001G009082P03LogArgument : Rat := ((4964013386617140392767963796556753537628801 : Rat) / 1567012019196182647394465542493167876562500)
def q11EdgeS001G009082P03AtanArgument : Rat := ((2225351921665062865599 : Rat) / 108729992912500000000)
theorem q11EdgeS001G009082P03U_exact : q11EdgeS001G009082X - pinnedEdge 3 = q11EdgeS001G009082P03U := by
  have hBridge1 : q11EdgeS001G009082X = N3.frac (12030916453220291240521) (5007214026496063645000) := rfl
  have hBridge2 : pinnedEdge 3 = N3.frac (20) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5007214026496063645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1251803506624015911250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12030916453220291240521 : Int) * 32 - (20 : Int) * 5007214026496063645000) * (1251803506624015911250 : Int) = (2225351921665062865599 : Int) * 5007214026496063645000 * 32 := rfl
  have hBridge7 : (q11EdgeS001G009082X - pinnedEdge 3) = N3.frac (2225351921665062865599) (1251803506624015911250) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS001G009082P03U = N3.frac (2225351921665062865599) (1251803506624015911250) := rfl
  have hInt9 : (1251803506624015911250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1251803506624015911250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (2225351921665062865599 : Int) * 1251803506624015911250 = (2225351921665062865599 : Int) * 1251803506624015911250 := rfl
  have hBridge12 : (q11EdgeS001G009082X - pinnedEdge 3) = q11EdgeS001G009082P03U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS001G009082P03LogArgument_exact : q11EdgeS001G009082P03U ^ 2 + q11EdgeS001G009082Y ^ 2 = q11EdgeS001G009082P03LogArgument := by
  have hBridge1 : q11EdgeS001G009082P03U = N3.frac (2225351921665062865599) (1251803506624015911250) := rfl
  have hInt2 : (1251803506624015911250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1251803506624015911250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1567012019196182647394465542493167876562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2225351921665062865599 : Int) * (2225351921665062865599 : Int) * (1567012019196182647394465542493167876562500 : Int) = (4952191175258388092535307546556753537628801 : Int) * 1251803506624015911250 * 1251803506624015911250 := rfl
  have hBridge6 : (q11EdgeS001G009082P03U * q11EdgeS001G009082P03U) = N3.frac (4952191175258388092535307546556753537628801) (1567012019196182647394465542493167876562500) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G009082P03U ^ 2) = (q11EdgeS001G009082P03U * q11EdgeS001G009082P03U) := pow_two q11EdgeS001G009082P03U
  have hBridge8 : (q11EdgeS001G009082P03U ^ 2) = N3.frac (4952191175258388092535307546556753537628801) (1567012019196182647394465542493167876562500) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G009082Y = N3.frac (86983994330000000) (1001442805299212729) := rfl
  have hInt10 : (1001442805299212729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1001442805299212729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1002887692285556894332457947195627441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (86983994330000000 : Int) * (86983994330000000 : Int) * (1002887692285556894332457947195627441 : Int) = (7566215269601472148900000000000000 : Int) * 1001442805299212729 * 1001442805299212729 := rfl
  have hBridge14 : (q11EdgeS001G009082Y * q11EdgeS001G009082Y) = N3.frac (7566215269601472148900000000000000) (1002887692285556894332457947195627441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS001G009082Y ^ 2) = (q11EdgeS001G009082Y * q11EdgeS001G009082Y) := pow_two q11EdgeS001G009082Y
  have hBridge16 : (q11EdgeS001G009082Y ^ 2) = N3.frac (7566215269601472148900000000000000) (1002887692285556894332457947195627441) := hBridge15.trans hBridge14
  have hInt17 : (1567012019196182647394465542493167876562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1002887692285556894332457947195627441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1567012019196182647394465542493167876562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((4952191175258388092535307546556753537628801 : Int) * 1002887692285556894332457947195627441 + (7566215269601472148900000000000000 : Int) * 1567012019196182647394465542493167876562500) * (1567012019196182647394465542493167876562500 : Int) = (4964013386617140392767963796556753537628801 : Int) * 1567012019196182647394465542493167876562500 * 1002887692285556894332457947195627441 := rfl
  have hBridge21 : ((q11EdgeS001G009082P03U ^ 2) + (q11EdgeS001G009082Y ^ 2)) = N3.frac (4964013386617140392767963796556753537628801) (1567012019196182647394465542493167876562500) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G009082P03LogArgument = N3.frac (4964013386617140392767963796556753537628801) (1567012019196182647394465542493167876562500) := rfl
  have hInt23 : (1567012019196182647394465542493167876562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1567012019196182647394465542493167876562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4964013386617140392767963796556753537628801 : Int) * 1567012019196182647394465542493167876562500 = (4964013386617140392767963796556753537628801 : Int) * 1567012019196182647394465542493167876562500 := rfl
  have hBridge26 : ((q11EdgeS001G009082P03U ^ 2) + (q11EdgeS001G009082Y ^ 2)) = q11EdgeS001G009082P03LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G009082P03AtanArgument_exact : q11EdgeS001G009082P03U / q11EdgeS001G009082Y = q11EdgeS001G009082P03AtanArgument := by
  have hBridge1 : q11EdgeS001G009082P03U = N3.frac (2225351921665062865599) (1251803506624015911250) := rfl
  have hBridge2 : q11EdgeS001G009082Y = N3.frac (86983994330000000) (1001442805299212729) := rfl
  have hInt3 : (1251803506624015911250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1001442805299212729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (108729992912500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (86983994330000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (2225351921665062865599 : Int) * 1001442805299212729 * (108729992912500000000 : Int) = (2225351921665062865599 : Int) * 1251803506624015911250 * (86983994330000000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G009082P03U / q11EdgeS001G009082Y) = N3.frac (2225351921665062865599) (108729992912500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G009082P03AtanArgument = N3.frac (2225351921665062865599) (108729992912500000000) := rfl
  have hInt10 : (108729992912500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (108729992912500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (2225351921665062865599 : Int) * 108729992912500000000 = (2225351921665062865599 : Int) * 108729992912500000000 := rfl
  have hBridge13 : (q11EdgeS001G009082P03U / q11EdgeS001G009082Y) = q11EdgeS001G009082P03AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G009082P03LogK : Int := 2
def q11EdgeS001G009082P03LogDown : Rat := ((870763971839 : Rat) / 1099511627776)
def q11EdgeS001G009082P03LogUp : Rat := ((3401421765 : Rat) / 4294967296)
def q11EdgeS001G009082P03LogY : Rat := ((-228747655937 : Rat) / 1970275599615)
theorem q11EdgeS001G009082P03LogK_exact : logRed q11EdgeS001G009082P03LogArgument = q11EdgeS001G009082P03LogK := by
  have hBridge1 : q11EdgeS001G009082P03LogArgument = N3.frac (4964013386617140392767963796556753537628801) (1567012019196182647394465542493167876562500) := rfl
  have hInt2 : (1567012019196182647394465542493167876562500 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-57953282108064411035148452611106170188799 : Int) * 4964013386617140392767963796556753537628801 + (183585616867444737748654854489358358607968 : Int) * 1567012019196182647394465542493167876562500 = 1 := rfl
  have hBridge4 : q11EdgeS001G009082P03LogArgument.num = (4964013386617140392767963796556753537628801 : Int) ∧ q11EdgeS001G009082P03LogArgument.den = (1567012019196182647394465542493167876562500 : Nat) := N3.canonical hInt2 (-57953282108064411035148452611106170188799) (183585616867444737748654854489358358607968) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 141 ≤ 4964013386617140392767963796556753537628801 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (4964013386617140392767963796556753537628801 : Nat) < 2 ^ (141 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 4964013386617140392767963796556753537628801 = 141 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 140 ≤ 1567012019196182647394465542493167876562500 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (1567012019196182647394465542493167876562500 : Nat) < 2 ^ (140 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 1567012019196182647394465542493167876562500 = 140 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (1567012019196182647394465542493167876562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (3134024038392365294788931084986335753125000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4964013386617140392767963796556753537628801 : Int) * 1 * (3134024038392365294788931084986335753125000 : Int) = (4964013386617140392767963796556753537628801 : Int) * 1567012019196182647394465542493167876562500 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS001G009082P03LogArgument / pow2z (1 : Int)) = N3.frac (4964013386617140392767963796556753537628801) (3134024038392365294788931084986335753125000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt40 : 0 < (3134024038392365294788931084986335753125000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3134024038392365294788931084986335753124999 rfl
  have hInt41 : (4 : Int) * 3134024038392365294788931084986335753125000 < (4964013386617140392767963796556753537628801 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2355944006281959999148167049724917600386402 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS001G009082P03LogArgument / pow2z (1 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (141 : Int) - 140 = 1 := rfl
  have he : (Nat.log2 q11EdgeS001G009082P03LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G009082P03LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 4964013386617140392767963796556753537628801 : Int) - (Nat.log2 1567012019196182647394465542493167876562500 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS001G009082P03LogArgument (1) he hBridge42
theorem q11EdgeS001G009082P03LogDown_exact : rdn (q11EdgeS001G009082P03LogArgument / pow2z q11EdgeS001G009082P03LogK) = q11EdgeS001G009082P03LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G009082P03LogK = pow2z (2 : Int) := by simp only [q11EdgeS001G009082P03LogK]
  have hBridge8 : pow2z q11EdgeS001G009082P03LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G009082P03LogArgument = N3.frac (4964013386617140392767963796556753537628801) (1567012019196182647394465542493167876562500) := rfl
  have hInt10 : (1567012019196182647394465542493167876562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6268048076784730589577862169972671506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4964013386617140392767963796556753537628801 : Int) * 1 * (6268048076784730589577862169972671506250000 : Int) = (4964013386617140392767963796556753537628801 : Int) * 1567012019196182647394465542493167876562500 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS001G009082P03LogArgument / pow2z q11EdgeS001G009082P03LogK) = N3.frac (4964013386617140392767963796556753537628801) (6268048076784730589577862169972671506250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (6268048076784730589577862169972671506250000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (870763971839 : Int) * 6268048076784730589577862169972671506250000 ≤ (4964013386617140392767963796556753537628801 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2389190586244410745246223256416742275426576 rfl
  have hInt18 : (4964013386617140392767963796556753537628801 : Int) * 1099511627776 < ((870763971839 : Int)+1) * 6268048076784730589577862169972671506250000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3878857490540319844331638913555929230823423 rfl
  have hBridge19 : (rdn (q11EdgeS001G009082P03LogArgument / pow2z q11EdgeS001G009082P03LogK)) = N3.frac (870763971839) 1099511627776 := root129_rdn_cert (870763971839 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G009082P03LogDown = N3.frac (870763971839) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (870763971839 : Int) * 1099511627776 = (870763971839 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS001G009082P03LogArgument / pow2z q11EdgeS001G009082P03LogK)) = q11EdgeS001G009082P03LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G009082P03LogUp_exact : rup (q11EdgeS001G009082P03LogArgument / pow2z q11EdgeS001G009082P03LogK) = q11EdgeS001G009082P03LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G009082P03LogK = pow2z (2 : Int) := by simp only [q11EdgeS001G009082P03LogK]
  have hBridge8 : pow2z q11EdgeS001G009082P03LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G009082P03LogArgument = N3.frac (4964013386617140392767963796556753537628801) (1567012019196182647394465542493167876562500) := rfl
  have hInt10 : (1567012019196182647394465542493167876562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6268048076784730589577862169972671506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4964013386617140392767963796556753537628801 : Int) * 1 * (6268048076784730589577862169972671506250000 : Int) = (4964013386617140392767963796556753537628801 : Int) * 1567012019196182647394465542493167876562500 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS001G009082P03LogArgument / pow2z q11EdgeS001G009082P03LogK) = N3.frac (4964013386617140392767963796556753537628801) (6268048076784730589577862169972671506250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (6268048076784730589577862169972671506250000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((870763971840 : Int)-1) * 6268048076784730589577862169972671506250000 < (4964013386617140392767963796556753537628801 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2389190586244410745246223256416742275426575 rfl
  have hInt18 : (4964013386617140392767963796556753537628801 : Int) * 1099511627776 ≤ (870763971840 : Int) * 6268048076784730589577862169972671506250000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3878857490540319844331638913555929230823424 rfl
  have hBridge19 : (rup (q11EdgeS001G009082P03LogArgument / pow2z q11EdgeS001G009082P03LogK)) = N3.frac (870763971840) 1099511627776 := root129_rup_cert (870763971840 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G009082P03LogUp = N3.frac (3401421765) (4294967296) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (4294967296 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (870763971840 : Int) * 4294967296 = (3401421765 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS001G009082P03LogArgument / pow2z q11EdgeS001G009082P03LogK)) = q11EdgeS001G009082P03LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G009082P03LogY_exact : logCoordinate q11EdgeS001G009082P03LogDown = q11EdgeS001G009082P03LogY := by
  have hBridge1 : q11EdgeS001G009082P03LogDown = N3.frac (870763971839) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((870763971839 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-228747655937 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS001G009082P03LogDown - (1 : Rat)) = N3.frac (-228747655937) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((870763971839 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1970275599615 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS001G009082P03LogDown + (1 : Rat)) = N3.frac (1970275599615) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1970275599615 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1970275599615 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-228747655937 : Int) * 1099511627776 * (1970275599615 : Int) = (-228747655937 : Int) * 1099511627776 * (1970275599615 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G009082P03LogDown - (1 : Rat)) / (q11EdgeS001G009082P03LogDown + (1 : Rat))) = N3.frac (-228747655937) (1970275599615) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G009082P03LogDown = ((q11EdgeS001G009082P03LogDown - (1 : Rat)) / (q11EdgeS001G009082P03LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G009082P03LogDown = N3.frac (-228747655937) (1970275599615) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G009082P03LogY = N3.frac (-228747655937) (1970275599615) := rfl
  have hInt23 : (1970275599615 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1970275599615 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-228747655937 : Int) * 1970275599615 = (-228747655937 : Int) * 1970275599615 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G009082P03LogDown = q11EdgeS001G009082P03LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G009082P03LogH0 : Rat := ((22730136571211403495689443064427939976368012703569978405502020494218129375124693480167150365871935604255817047499687120955956 : Rat) / 22627639973060867414954366862951965089838074766345800326217522234454568685604501947228990448755363273316600610054199130859375)
def q11EdgeS001G009082P03LogH1 : Rat := ((1958827293565183456926177944523619991413259572764957383811976668939412621341286922121955506524746949 : Rat) / 5828882518354545503742531018129708805330841289915862759382995148769551276857811926073780652530859375)
def q11EdgeS001G009082P03LogH2 : Rat := ((303226096580362190115223597698671743091641876987814945294746822769634555296 : Rat) / 1501520770757750062488590357470185870343312858891925434313619903589514859375)
def q11EdgeS001G009082P03LogH3 : Rat := ((55841663850904118719610477470876572569087040869309 : Rat) / 386791913873295272549748211007180728519880646699375)
def q11EdgeS001G009082P03LogH4 : Rat := ((1598991656803362031546748 : Rat) / 14233948440940241889876825)
def q11EdgeS001G009082P03LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G009082P03LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G009082P03LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G009082P03LogP1 : Rat := ((52325490096672131347969 : Rat) / 3881985938438247788148225)
def q11EdgeS001G009082P03LogP2 : Rat := ((2737956913856933293599177838978970624960424961 : Rat) / 15069814826232283346094086143136911500774570650625)
def q11EdgeS001G009082P03LogP3 : Rat := ((143264937381135954886348143996680140429144734645555391042316004254209 : Rat) / 58500809250301950486568455485851397545843358138646445492738437802188890625)
def q11EdgeS001G009082P03LogP4 : Rat := ((7496408062136982440113789900376481695125411940294129949035229157921833659673107433711851521 : Rat) / 227099318896930344301657052654404239168734076230488159456480330471540958838616049067809635812890625)
def q11EdgeS001G009082P03LogP5 : Rat := ((392253225815961798121229835663374184033095336822110937199116169366912428946367432452645745375227737091940512910849 : Rat) / 881596362586787042141079228426699938565119796091394817904578788355372805932642933008921705795663504155192231560553212890625)
def q11EdgeS001G009082P03LogP6 : Rat := ((20524842282820806275719634126631024717686295422746149803871364605145534747204459358193165815408375101548309716369752997480234186294215681 : Rat) / 3422344682940214258135462976986156290367368382561669288897525188765626825330491322135019266986096945085644543134811395041726184159922492168212890625)
theorem q11EdgeS001G009082P03LogH6_exact : hsum (q11EdgeS001G009082P03LogY ^ 2) 6 0 = q11EdgeS001G009082P03LogH6 := by
  have hBridge1 : q11EdgeS001G009082P03LogY = N3.frac (-228747655937) (1970275599615) := rfl
  have hInt2 : (1970275599615 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1970275599615 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3881985938438247788148225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-228747655937 : Int) * (-228747655937 : Int) * (3881985938438247788148225 : Int) = (52325490096672131347969 : Int) * 1970275599615 * 1970275599615 := rfl
  have hBridge6 : (q11EdgeS001G009082P03LogY * q11EdgeS001G009082P03LogY) = N3.frac (52325490096672131347969) (3881985938438247788148225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G009082P03LogY ^ 2) = (q11EdgeS001G009082P03LogY * q11EdgeS001G009082P03LogY) := pow_two q11EdgeS001G009082P03LogY
  have hBridge8 : (q11EdgeS001G009082P03LogY ^ 2) = N3.frac (52325490096672131347969) (3881985938438247788148225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G009082P03LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G009082P03LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G009082P03LogH5_exact : hsum (q11EdgeS001G009082P03LogY ^ 2) 5 1 = q11EdgeS001G009082P03LogH5 := by
  have hBridge1 : q11EdgeS001G009082P03LogY = N3.frac (-228747655937) (1970275599615) := rfl
  have hInt2 : (1970275599615 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1970275599615 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3881985938438247788148225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-228747655937 : Int) * (-228747655937 : Int) * (3881985938438247788148225 : Int) = (52325490096672131347969 : Int) * 1970275599615 * 1970275599615 := rfl
  have hBridge6 : (q11EdgeS001G009082P03LogY * q11EdgeS001G009082P03LogY) = N3.frac (52325490096672131347969) (3881985938438247788148225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G009082P03LogY ^ 2) = (q11EdgeS001G009082P03LogY * q11EdgeS001G009082P03LogY) := pow_two q11EdgeS001G009082P03LogY
  have hBridge8 : (q11EdgeS001G009082P03LogY ^ 2) = N3.frac (52325490096672131347969) (3881985938438247788148225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G009082P03LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G009082P03LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3881985938438247788148225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (52325490096672131347969 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3881985938438247788148225 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G009082P03LogY ^ 2) * q11EdgeS001G009082P03LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G009082P03LogY ^ 2) * q11EdgeS001G009082P03LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G009082P03LogY ^ 2) * q11EdgeS001G009082P03LogH6)) = q11EdgeS001G009082P03LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G009082P03LogY ^ 2) 5 0 q11EdgeS001G009082P03LogH6 q11EdgeS001G009082P03LogH5 q11EdgeS001G009082P03LogH6_exact hBridge32
theorem q11EdgeS001G009082P03LogH4_exact : hsum (q11EdgeS001G009082P03LogY ^ 2) 4 2 = q11EdgeS001G009082P03LogH4 := by
  have hBridge1 : q11EdgeS001G009082P03LogY = N3.frac (-228747655937) (1970275599615) := rfl
  have hInt2 : (1970275599615 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1970275599615 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3881985938438247788148225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-228747655937 : Int) * (-228747655937 : Int) * (3881985938438247788148225 : Int) = (52325490096672131347969 : Int) * 1970275599615 * 1970275599615 := rfl
  have hBridge6 : (q11EdgeS001G009082P03LogY * q11EdgeS001G009082P03LogY) = N3.frac (52325490096672131347969) (3881985938438247788148225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G009082P03LogY ^ 2) = (q11EdgeS001G009082P03LogY * q11EdgeS001G009082P03LogY) := pow_two q11EdgeS001G009082P03LogY
  have hBridge8 : (q11EdgeS001G009082P03LogY ^ 2) = N3.frac (52325490096672131347969) (3881985938438247788148225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G009082P03LogH4 = N3.frac (1598991656803362031546748) (14233948440940241889876825) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G009082P03LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3881985938438247788148225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (42701845322820725669630475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (52325490096672131347969 : Int) * (1 : Int) * (42701845322820725669630475 : Int) = (52325490096672131347969 : Int) * 3881985938438247788148225 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G009082P03LogY ^ 2) * q11EdgeS001G009082P03LogH5) = N3.frac (52325490096672131347969) (42701845322820725669630475) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (42701845322820725669630475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (14233948440940241889876825 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 42701845322820725669630475 + (52325490096672131347969 : Int) * 9) * (14233948440940241889876825 : Int) = (1598991656803362031546748 : Int) * 9 * 42701845322820725669630475 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G009082P03LogY ^ 2) * q11EdgeS001G009082P03LogH5)) = N3.frac (1598991656803362031546748) (14233948440940241889876825) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (14233948440940241889876825 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (14233948440940241889876825 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1598991656803362031546748 : Int) * 14233948440940241889876825 = (1598991656803362031546748 : Int) * 14233948440940241889876825 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G009082P03LogY ^ 2) * q11EdgeS001G009082P03LogH5)) = q11EdgeS001G009082P03LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G009082P03LogY ^ 2) 4 1 q11EdgeS001G009082P03LogH5 q11EdgeS001G009082P03LogH4 q11EdgeS001G009082P03LogH5_exact hBridge32
theorem q11EdgeS001G009082P03LogH3_exact : hsum (q11EdgeS001G009082P03LogY ^ 2) 3 3 = q11EdgeS001G009082P03LogH3 := by
  have hBridge1 : q11EdgeS001G009082P03LogY = N3.frac (-228747655937) (1970275599615) := rfl
  have hInt2 : (1970275599615 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1970275599615 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3881985938438247788148225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-228747655937 : Int) * (-228747655937 : Int) * (3881985938438247788148225 : Int) = (52325490096672131347969 : Int) * 1970275599615 * 1970275599615 := rfl
  have hBridge6 : (q11EdgeS001G009082P03LogY * q11EdgeS001G009082P03LogY) = N3.frac (52325490096672131347969) (3881985938438247788148225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G009082P03LogY ^ 2) = (q11EdgeS001G009082P03LogY * q11EdgeS001G009082P03LogY) := pow_two q11EdgeS001G009082P03LogY
  have hBridge8 : (q11EdgeS001G009082P03LogY ^ 2) = N3.frac (52325490096672131347969) (3881985938438247788148225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G009082P03LogH3 = N3.frac (55841663850904118719610477470876572569087040869309) (386791913873295272549748211007180728519880646699375) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G009082P03LogH4 = N3.frac (1598991656803362031546748) (14233948440940241889876825) := rfl
  have hInt19 : (3881985938438247788148225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (14233948440940241889876825 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (55255987696185038935678315858168675502840092385625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (52325490096672131347969 : Int) * (1598991656803362031546748 : Int) * (55255987696185038935678315858168675502840092385625 : Int) = (83668022102725683418880230386842438035278354812 : Int) * 3881985938438247788148225 * 14233948440940241889876825 := rfl
  have hBridge23 : ((q11EdgeS001G009082P03LogY ^ 2) * q11EdgeS001G009082P03LogH4) = N3.frac (83668022102725683418880230386842438035278354812) (55255987696185038935678315858168675502840092385625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (55255987696185038935678315858168675502840092385625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (386791913873295272549748211007180728519880646699375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 55255987696185038935678315858168675502840092385625 + (83668022102725683418880230386842438035278354812 : Int) * 7) * (386791913873295272549748211007180728519880646699375 : Int) = (55841663850904118719610477470876572569087040869309 : Int) * 7 * 55255987696185038935678315858168675502840092385625 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G009082P03LogY ^ 2) * q11EdgeS001G009082P03LogH4)) = N3.frac (55841663850904118719610477470876572569087040869309) (386791913873295272549748211007180728519880646699375) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (386791913873295272549748211007180728519880646699375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (386791913873295272549748211007180728519880646699375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (55841663850904118719610477470876572569087040869309 : Int) * 386791913873295272549748211007180728519880646699375 = (55841663850904118719610477470876572569087040869309 : Int) * 386791913873295272549748211007180728519880646699375 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G009082P03LogY ^ 2) * q11EdgeS001G009082P03LogH4)) = q11EdgeS001G009082P03LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G009082P03LogY ^ 2) 3 2 q11EdgeS001G009082P03LogH4 q11EdgeS001G009082P03LogH3 q11EdgeS001G009082P03LogH4_exact hBridge32
theorem q11EdgeS001G009082P03LogH2_exact : hsum (q11EdgeS001G009082P03LogY ^ 2) 2 4 = q11EdgeS001G009082P03LogH2 := by
  have hBridge1 : q11EdgeS001G009082P03LogY = N3.frac (-228747655937) (1970275599615) := rfl
  have hInt2 : (1970275599615 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1970275599615 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3881985938438247788148225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-228747655937 : Int) * (-228747655937 : Int) * (3881985938438247788148225 : Int) = (52325490096672131347969 : Int) * 1970275599615 * 1970275599615 := rfl
  have hBridge6 : (q11EdgeS001G009082P03LogY * q11EdgeS001G009082P03LogY) = N3.frac (52325490096672131347969) (3881985938438247788148225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G009082P03LogY ^ 2) = (q11EdgeS001G009082P03LogY * q11EdgeS001G009082P03LogY) := pow_two q11EdgeS001G009082P03LogY
  have hBridge8 : (q11EdgeS001G009082P03LogY ^ 2) = N3.frac (52325490096672131347969) (3881985938438247788148225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G009082P03LogH2 = N3.frac (303226096580362190115223597698671743091641876987814945294746822769634555296) (1501520770757750062488590357470185870343312858891925434313619903589514859375) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G009082P03LogH3 = N3.frac (55841663850904118719610477470876572569087040869309) (386791913873295272549748211007180728519880646699375) := rfl
  have hInt19 : (3881985938438247788148225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (386791913873295272549748211007180728519880646699375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1501520770757750062488590357470185870343312858891925434313619903589514859375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (52325490096672131347969 : Int) * (55841663850904118719610477470876572569087040869309 : Int) * (1501520770757750062488590357470185870343312858891925434313619903589514859375 : Int) = (2921942428812177617505526204634569022979305209429858432022842051731583421 : Int) * 3881985938438247788148225 * 386791913873295272549748211007180728519880646699375 := rfl
  have hBridge23 : ((q11EdgeS001G009082P03LogY ^ 2) * q11EdgeS001G009082P03LogH3) = N3.frac (2921942428812177617505526204634569022979305209429858432022842051731583421) (1501520770757750062488590357470185870343312858891925434313619903589514859375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1501520770757750062488590357470185870343312858891925434313619903589514859375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1501520770757750062488590357470185870343312858891925434313619903589514859375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1501520770757750062488590357470185870343312858891925434313619903589514859375 + (2921942428812177617505526204634569022979305209429858432022842051731583421 : Int) * 5) * (1501520770757750062488590357470185870343312858891925434313619903589514859375 : Int) = (303226096580362190115223597698671743091641876987814945294746822769634555296 : Int) * 5 * 1501520770757750062488590357470185870343312858891925434313619903589514859375 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G009082P03LogY ^ 2) * q11EdgeS001G009082P03LogH3)) = N3.frac (303226096580362190115223597698671743091641876987814945294746822769634555296) (1501520770757750062488590357470185870343312858891925434313619903589514859375) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1501520770757750062488590357470185870343312858891925434313619903589514859375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1501520770757750062488590357470185870343312858891925434313619903589514859375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (303226096580362190115223597698671743091641876987814945294746822769634555296 : Int) * 1501520770757750062488590357470185870343312858891925434313619903589514859375 = (303226096580362190115223597698671743091641876987814945294746822769634555296 : Int) * 1501520770757750062488590357470185870343312858891925434313619903589514859375 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G009082P03LogY ^ 2) * q11EdgeS001G009082P03LogH3)) = q11EdgeS001G009082P03LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G009082P03LogY ^ 2) 2 3 q11EdgeS001G009082P03LogH3 q11EdgeS001G009082P03LogH2 q11EdgeS001G009082P03LogH3_exact hBridge32
theorem q11EdgeS001G009082P03LogH1_exact : hsum (q11EdgeS001G009082P03LogY ^ 2) 1 5 = q11EdgeS001G009082P03LogH1 := by
  have hBridge1 : q11EdgeS001G009082P03LogY = N3.frac (-228747655937) (1970275599615) := rfl
  have hInt2 : (1970275599615 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1970275599615 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3881985938438247788148225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-228747655937 : Int) * (-228747655937 : Int) * (3881985938438247788148225 : Int) = (52325490096672131347969 : Int) * 1970275599615 * 1970275599615 := rfl
  have hBridge6 : (q11EdgeS001G009082P03LogY * q11EdgeS001G009082P03LogY) = N3.frac (52325490096672131347969) (3881985938438247788148225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G009082P03LogY ^ 2) = (q11EdgeS001G009082P03LogY * q11EdgeS001G009082P03LogY) := pow_two q11EdgeS001G009082P03LogY
  have hBridge8 : (q11EdgeS001G009082P03LogY ^ 2) = N3.frac (52325490096672131347969) (3881985938438247788148225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G009082P03LogH1 = N3.frac (1958827293565183456926177944523619991413259572764957383811976668939412621341286922121955506524746949) (5828882518354545503742531018129708805330841289915862759382995148769551276857811926073780652530859375) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G009082P03LogH2 = N3.frac (303226096580362190115223597698671743091641876987814945294746822769634555296) (1501520770757750062488590357470185870343312858891925434313619903589514859375) := rfl
  have hInt19 : (3881985938438247788148225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1501520770757750062488590357470185870343312858891925434313619903589514859375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (5828882518354545503742531018129708805330841289915862759382995148769551276857811926073780652530859375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (52325490096672131347969 : Int) * (303226096580362190115223597698671743091641876987814945294746822769634555296 : Int) * (5828882518354545503742531018129708805330841289915862759382995148769551276857811926073780652530859375 : Int) = (15866454113668289012000938480383722969645809459669797350978286016228862388682946764028622347793824 : Int) * 3881985938438247788148225 * 1501520770757750062488590357470185870343312858891925434313619903589514859375 := rfl
  have hBridge23 : ((q11EdgeS001G009082P03LogY ^ 2) * q11EdgeS001G009082P03LogH2) = N3.frac (15866454113668289012000938480383722969645809459669797350978286016228862388682946764028622347793824) (5828882518354545503742531018129708805330841289915862759382995148769551276857811926073780652530859375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (5828882518354545503742531018129708805330841289915862759382995148769551276857811926073780652530859375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (5828882518354545503742531018129708805330841289915862759382995148769551276857811926073780652530859375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 5828882518354545503742531018129708805330841289915862759382995148769551276857811926073780652530859375 + (15866454113668289012000938480383722969645809459669797350978286016228862388682946764028622347793824 : Int) * 3) * (5828882518354545503742531018129708805330841289915862759382995148769551276857811926073780652530859375 : Int) = (1958827293565183456926177944523619991413259572764957383811976668939412621341286922121955506524746949 : Int) * 3 * 5828882518354545503742531018129708805330841289915862759382995148769551276857811926073780652530859375 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G009082P03LogY ^ 2) * q11EdgeS001G009082P03LogH2)) = N3.frac (1958827293565183456926177944523619991413259572764957383811976668939412621341286922121955506524746949) (5828882518354545503742531018129708805330841289915862759382995148769551276857811926073780652530859375) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (5828882518354545503742531018129708805330841289915862759382995148769551276857811926073780652530859375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (5828882518354545503742531018129708805330841289915862759382995148769551276857811926073780652530859375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1958827293565183456926177944523619991413259572764957383811976668939412621341286922121955506524746949 : Int) * 5828882518354545503742531018129708805330841289915862759382995148769551276857811926073780652530859375 = (1958827293565183456926177944523619991413259572764957383811976668939412621341286922121955506524746949 : Int) * 5828882518354545503742531018129708805330841289915862759382995148769551276857811926073780652530859375 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G009082P03LogY ^ 2) * q11EdgeS001G009082P03LogH2)) = q11EdgeS001G009082P03LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G009082P03LogY ^ 2) 1 4 q11EdgeS001G009082P03LogH2 q11EdgeS001G009082P03LogH1 q11EdgeS001G009082P03LogH2_exact hBridge32
theorem q11EdgeS001G009082P03LogH0_exact : hsum (q11EdgeS001G009082P03LogY ^ 2) 0 6 = q11EdgeS001G009082P03LogH0 := by
  have hBridge1 : q11EdgeS001G009082P03LogY = N3.frac (-228747655937) (1970275599615) := rfl
  have hInt2 : (1970275599615 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1970275599615 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3881985938438247788148225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-228747655937 : Int) * (-228747655937 : Int) * (3881985938438247788148225 : Int) = (52325490096672131347969 : Int) * 1970275599615 * 1970275599615 := rfl
  have hBridge6 : (q11EdgeS001G009082P03LogY * q11EdgeS001G009082P03LogY) = N3.frac (52325490096672131347969) (3881985938438247788148225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G009082P03LogY ^ 2) = (q11EdgeS001G009082P03LogY * q11EdgeS001G009082P03LogY) := pow_two q11EdgeS001G009082P03LogY
  have hBridge8 : (q11EdgeS001G009082P03LogY ^ 2) = N3.frac (52325490096672131347969) (3881985938438247788148225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G009082P03LogH0 = N3.frac (22730136571211403495689443064427939976368012703569978405502020494218129375124693480167150365871935604255817047499687120955956) (22627639973060867414954366862951965089838074766345800326217522234454568685604501947228990448755363273316600610054199130859375) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G009082P03LogH1 = N3.frac (1958827293565183456926177944523619991413259572764957383811976668939412621341286922121955506524746949) (5828882518354545503742531018129708805330841289915862759382995148769551276857811926073780652530859375) := rfl
  have hInt19 : (3881985938438247788148225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (5828882518354545503742531018129708805330841289915862759382995148769551276857811926073780652530859375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (22627639973060867414954366862951965089838074766345800326217522234454568685604501947228990448755363273316600610054199130859375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (52325490096672131347969 : Int) * (1958827293565183456926177944523619991413259572764957383811976668939412621341286922121955506524746949 : Int) * (22627639973060867414954366862951965089838074766345800326217522234454568685604501947228990448755363273316600610054199130859375 : Int) = (102496598150536080735076201475974886529937937224178079284498259763560689520191532938159917116572330939216437445487990096581 : Int) * 3881985938438247788148225 * 5828882518354545503742531018129708805330841289915862759382995148769551276857811926073780652530859375 := rfl
  have hBridge23 : ((q11EdgeS001G009082P03LogY ^ 2) * q11EdgeS001G009082P03LogH1) = N3.frac (102496598150536080735076201475974886529937937224178079284498259763560689520191532938159917116572330939216437445487990096581) (22627639973060867414954366862951965089838074766345800326217522234454568685604501947228990448755363273316600610054199130859375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (22627639973060867414954366862951965089838074766345800326217522234454568685604501947228990448755363273316600610054199130859375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (22627639973060867414954366862951965089838074766345800326217522234454568685604501947228990448755363273316600610054199130859375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 22627639973060867414954366862951965089838074766345800326217522234454568685604501947228990448755363273316600610054199130859375 + (102496598150536080735076201475974886529937937224178079284498259763560689520191532938159917116572330939216437445487990096581 : Int) * 1) * (22627639973060867414954366862951965089838074766345800326217522234454568685604501947228990448755363273316600610054199130859375 : Int) = (22730136571211403495689443064427939976368012703569978405502020494218129375124693480167150365871935604255817047499687120955956 : Int) * 1 * 22627639973060867414954366862951965089838074766345800326217522234454568685604501947228990448755363273316600610054199130859375 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G009082P03LogY ^ 2) * q11EdgeS001G009082P03LogH1)) = N3.frac (22730136571211403495689443064427939976368012703569978405502020494218129375124693480167150365871935604255817047499687120955956) (22627639973060867414954366862951965089838074766345800326217522234454568685604501947228990448755363273316600610054199130859375) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (22627639973060867414954366862951965089838074766345800326217522234454568685604501947228990448755363273316600610054199130859375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (22627639973060867414954366862951965089838074766345800326217522234454568685604501947228990448755363273316600610054199130859375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (22730136571211403495689443064427939976368012703569978405502020494218129375124693480167150365871935604255817047499687120955956 : Int) * 22627639973060867414954366862951965089838074766345800326217522234454568685604501947228990448755363273316600610054199130859375 = (22730136571211403495689443064427939976368012703569978405502020494218129375124693480167150365871935604255817047499687120955956 : Int) * 22627639973060867414954366862951965089838074766345800326217522234454568685604501947228990448755363273316600610054199130859375 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G009082P03LogY ^ 2) * q11EdgeS001G009082P03LogH1)) = q11EdgeS001G009082P03LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G009082P03LogY ^ 2) 0 5 q11EdgeS001G009082P03LogH1 q11EdgeS001G009082P03LogH0 q11EdgeS001G009082P03LogH1_exact hBridge32
theorem q11EdgeS001G009082P03LogP0_exact : (q11EdgeS001G009082P03LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G009082P03LogP0 := by
  have hBridge1 : q11EdgeS001G009082P03LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G009082P03LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G009082P03LogP1_exact : (q11EdgeS001G009082P03LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G009082P03LogP1 := by
  have hBridge1 : q11EdgeS001G009082P03LogP1 = N3.frac (52325490096672131347969) (3881985938438247788148225) := rfl
  have hBridge2 : q11EdgeS001G009082P03LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G009082P03LogY = N3.frac (-228747655937) (1970275599615) := rfl
  have hInt4 : (1970275599615 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1970275599615 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3881985938438247788148225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-228747655937 : Int) * (-228747655937 : Int) * (3881985938438247788148225 : Int) = (52325490096672131347969 : Int) * 1970275599615 * 1970275599615 := rfl
  have hBridge8 : (q11EdgeS001G009082P03LogY * q11EdgeS001G009082P03LogY) = N3.frac (52325490096672131347969) (3881985938438247788148225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G009082P03LogY ^ 2) = (q11EdgeS001G009082P03LogY * q11EdgeS001G009082P03LogY) := pow_two q11EdgeS001G009082P03LogY
  have hBridge10 : (q11EdgeS001G009082P03LogY ^ 2) = N3.frac (52325490096672131347969) (3881985938438247788148225) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3881985938438247788148225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3881985938438247788148225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (52325490096672131347969 : Int) * (3881985938438247788148225 : Int) = (52325490096672131347969 : Int) * 1 * 3881985938438247788148225 := rfl
  have hBridge15 : (q11EdgeS001G009082P03LogP0 * (q11EdgeS001G009082P03LogY ^ 2)) = N3.frac (52325490096672131347969) (3881985938438247788148225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3881985938438247788148225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3881985938438247788148225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (52325490096672131347969 : Int) * 3881985938438247788148225 = (52325490096672131347969 : Int) * 3881985938438247788148225 := rfl
  have hBridge19 : (q11EdgeS001G009082P03LogP0 * (q11EdgeS001G009082P03LogY ^ 2)) = q11EdgeS001G009082P03LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G009082P03LogY ^ 2) 0 q11EdgeS001G009082P03LogP0 q11EdgeS001G009082P03LogP1 q11EdgeS001G009082P03LogP0_exact hBridge19
theorem q11EdgeS001G009082P03LogP2_exact : (q11EdgeS001G009082P03LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G009082P03LogP2 := by
  have hBridge1 : q11EdgeS001G009082P03LogP2 = N3.frac (2737956913856933293599177838978970624960424961) (15069814826232283346094086143136911500774570650625) := rfl
  have hBridge2 : q11EdgeS001G009082P03LogP1 = N3.frac (52325490096672131347969) (3881985938438247788148225) := rfl
  have hBridge3 : q11EdgeS001G009082P03LogY = N3.frac (-228747655937) (1970275599615) := rfl
  have hInt4 : (1970275599615 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1970275599615 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3881985938438247788148225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-228747655937 : Int) * (-228747655937 : Int) * (3881985938438247788148225 : Int) = (52325490096672131347969 : Int) * 1970275599615 * 1970275599615 := rfl
  have hBridge8 : (q11EdgeS001G009082P03LogY * q11EdgeS001G009082P03LogY) = N3.frac (52325490096672131347969) (3881985938438247788148225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G009082P03LogY ^ 2) = (q11EdgeS001G009082P03LogY * q11EdgeS001G009082P03LogY) := pow_two q11EdgeS001G009082P03LogY
  have hBridge10 : (q11EdgeS001G009082P03LogY ^ 2) = N3.frac (52325490096672131347969) (3881985938438247788148225) := hBridge9.trans hBridge8
  have hInt11 : (3881985938438247788148225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3881985938438247788148225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (15069814826232283346094086143136911500774570650625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (52325490096672131347969 : Int) * (52325490096672131347969 : Int) * (15069814826232283346094086143136911500774570650625 : Int) = (2737956913856933293599177838978970624960424961 : Int) * 3881985938438247788148225 * 3881985938438247788148225 := rfl
  have hBridge15 : (q11EdgeS001G009082P03LogP1 * (q11EdgeS001G009082P03LogY ^ 2)) = N3.frac (2737956913856933293599177838978970624960424961) (15069814826232283346094086143136911500774570650625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (15069814826232283346094086143136911500774570650625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (15069814826232283346094086143136911500774570650625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2737956913856933293599177838978970624960424961 : Int) * 15069814826232283346094086143136911500774570650625 = (2737956913856933293599177838978970624960424961 : Int) * 15069814826232283346094086143136911500774570650625 := rfl
  have hBridge19 : (q11EdgeS001G009082P03LogP1 * (q11EdgeS001G009082P03LogY ^ 2)) = q11EdgeS001G009082P03LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G009082P03LogY ^ 2) 1 q11EdgeS001G009082P03LogP1 q11EdgeS001G009082P03LogP2 q11EdgeS001G009082P03LogP1_exact hBridge19
theorem q11EdgeS001G009082P03LogP3_exact : (q11EdgeS001G009082P03LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G009082P03LogP3 := by
  have hBridge1 : q11EdgeS001G009082P03LogP3 = N3.frac (143264937381135954886348143996680140429144734645555391042316004254209) (58500809250301950486568455485851397545843358138646445492738437802188890625) := rfl
  have hBridge2 : q11EdgeS001G009082P03LogP2 = N3.frac (2737956913856933293599177838978970624960424961) (15069814826232283346094086143136911500774570650625) := rfl
  have hBridge3 : q11EdgeS001G009082P03LogY = N3.frac (-228747655937) (1970275599615) := rfl
  have hInt4 : (1970275599615 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1970275599615 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3881985938438247788148225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-228747655937 : Int) * (-228747655937 : Int) * (3881985938438247788148225 : Int) = (52325490096672131347969 : Int) * 1970275599615 * 1970275599615 := rfl
  have hBridge8 : (q11EdgeS001G009082P03LogY * q11EdgeS001G009082P03LogY) = N3.frac (52325490096672131347969) (3881985938438247788148225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G009082P03LogY ^ 2) = (q11EdgeS001G009082P03LogY * q11EdgeS001G009082P03LogY) := pow_two q11EdgeS001G009082P03LogY
  have hBridge10 : (q11EdgeS001G009082P03LogY ^ 2) = N3.frac (52325490096672131347969) (3881985938438247788148225) := hBridge9.trans hBridge8
  have hInt11 : (15069814826232283346094086143136911500774570650625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3881985938438247788148225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (58500809250301950486568455485851397545843358138646445492738437802188890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2737956913856933293599177838978970624960424961 : Int) * (52325490096672131347969 : Int) * (58500809250301950486568455485851397545843358138646445492738437802188890625 : Int) = (143264937381135954886348143996680140429144734645555391042316004254209 : Int) * 15069814826232283346094086143136911500774570650625 * 3881985938438247788148225 := rfl
  have hBridge15 : (q11EdgeS001G009082P03LogP2 * (q11EdgeS001G009082P03LogY ^ 2)) = N3.frac (143264937381135954886348143996680140429144734645555391042316004254209) (58500809250301950486568455485851397545843358138646445492738437802188890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (58500809250301950486568455485851397545843358138646445492738437802188890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (58500809250301950486568455485851397545843358138646445492738437802188890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (143264937381135954886348143996680140429144734645555391042316004254209 : Int) * 58500809250301950486568455485851397545843358138646445492738437802188890625 = (143264937381135954886348143996680140429144734645555391042316004254209 : Int) * 58500809250301950486568455485851397545843358138646445492738437802188890625 := rfl
  have hBridge19 : (q11EdgeS001G009082P03LogP2 * (q11EdgeS001G009082P03LogY ^ 2)) = q11EdgeS001G009082P03LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G009082P03LogY ^ 2) 2 q11EdgeS001G009082P03LogP2 q11EdgeS001G009082P03LogP3 q11EdgeS001G009082P03LogP2_exact hBridge19
theorem q11EdgeS001G009082P03LogP4_exact : (q11EdgeS001G009082P03LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G009082P03LogP4 := by
  have hBridge1 : q11EdgeS001G009082P03LogP4 = N3.frac (7496408062136982440113789900376481695125411940294129949035229157921833659673107433711851521) (227099318896930344301657052654404239168734076230488159456480330471540958838616049067809635812890625) := rfl
  have hBridge2 : q11EdgeS001G009082P03LogP3 = N3.frac (143264937381135954886348143996680140429144734645555391042316004254209) (58500809250301950486568455485851397545843358138646445492738437802188890625) := rfl
  have hBridge3 : q11EdgeS001G009082P03LogY = N3.frac (-228747655937) (1970275599615) := rfl
  have hInt4 : (1970275599615 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1970275599615 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3881985938438247788148225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-228747655937 : Int) * (-228747655937 : Int) * (3881985938438247788148225 : Int) = (52325490096672131347969 : Int) * 1970275599615 * 1970275599615 := rfl
  have hBridge8 : (q11EdgeS001G009082P03LogY * q11EdgeS001G009082P03LogY) = N3.frac (52325490096672131347969) (3881985938438247788148225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G009082P03LogY ^ 2) = (q11EdgeS001G009082P03LogY * q11EdgeS001G009082P03LogY) := pow_two q11EdgeS001G009082P03LogY
  have hBridge10 : (q11EdgeS001G009082P03LogY ^ 2) = N3.frac (52325490096672131347969) (3881985938438247788148225) := hBridge9.trans hBridge8
  have hInt11 : (58500809250301950486568455485851397545843358138646445492738437802188890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3881985938438247788148225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (227099318896930344301657052654404239168734076230488159456480330471540958838616049067809635812890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (143264937381135954886348143996680140429144734645555391042316004254209 : Int) * (52325490096672131347969 : Int) * (227099318896930344301657052654404239168734076230488159456480330471540958838616049067809635812890625 : Int) = (7496408062136982440113789900376481695125411940294129949035229157921833659673107433711851521 : Int) * 58500809250301950486568455485851397545843358138646445492738437802188890625 * 3881985938438247788148225 := rfl
  have hBridge15 : (q11EdgeS001G009082P03LogP3 * (q11EdgeS001G009082P03LogY ^ 2)) = N3.frac (7496408062136982440113789900376481695125411940294129949035229157921833659673107433711851521) (227099318896930344301657052654404239168734076230488159456480330471540958838616049067809635812890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (227099318896930344301657052654404239168734076230488159456480330471540958838616049067809635812890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (227099318896930344301657052654404239168734076230488159456480330471540958838616049067809635812890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (7496408062136982440113789900376481695125411940294129949035229157921833659673107433711851521 : Int) * 227099318896930344301657052654404239168734076230488159456480330471540958838616049067809635812890625 = (7496408062136982440113789900376481695125411940294129949035229157921833659673107433711851521 : Int) * 227099318896930344301657052654404239168734076230488159456480330471540958838616049067809635812890625 := rfl
  have hBridge19 : (q11EdgeS001G009082P03LogP3 * (q11EdgeS001G009082P03LogY ^ 2)) = q11EdgeS001G009082P03LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G009082P03LogY ^ 2) 3 q11EdgeS001G009082P03LogP3 q11EdgeS001G009082P03LogP4 q11EdgeS001G009082P03LogP3_exact hBridge19
theorem q11EdgeS001G009082P03LogP5_exact : (q11EdgeS001G009082P03LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G009082P03LogP5 := by
  have hBridge1 : q11EdgeS001G009082P03LogP5 = N3.frac (392253225815961798121229835663374184033095336822110937199116169366912428946367432452645745375227737091940512910849) (881596362586787042141079228426699938565119796091394817904578788355372805932642933008921705795663504155192231560553212890625) := rfl
  have hBridge2 : q11EdgeS001G009082P03LogP4 = N3.frac (7496408062136982440113789900376481695125411940294129949035229157921833659673107433711851521) (227099318896930344301657052654404239168734076230488159456480330471540958838616049067809635812890625) := rfl
  have hBridge3 : q11EdgeS001G009082P03LogY = N3.frac (-228747655937) (1970275599615) := rfl
  have hInt4 : (1970275599615 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1970275599615 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3881985938438247788148225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-228747655937 : Int) * (-228747655937 : Int) * (3881985938438247788148225 : Int) = (52325490096672131347969 : Int) * 1970275599615 * 1970275599615 := rfl
  have hBridge8 : (q11EdgeS001G009082P03LogY * q11EdgeS001G009082P03LogY) = N3.frac (52325490096672131347969) (3881985938438247788148225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G009082P03LogY ^ 2) = (q11EdgeS001G009082P03LogY * q11EdgeS001G009082P03LogY) := pow_two q11EdgeS001G009082P03LogY
  have hBridge10 : (q11EdgeS001G009082P03LogY ^ 2) = N3.frac (52325490096672131347969) (3881985938438247788148225) := hBridge9.trans hBridge8
  have hInt11 : (227099318896930344301657052654404239168734076230488159456480330471540958838616049067809635812890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3881985938438247788148225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (881596362586787042141079228426699938565119796091394817904578788355372805932642933008921705795663504155192231560553212890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7496408062136982440113789900376481695125411940294129949035229157921833659673107433711851521 : Int) * (52325490096672131347969 : Int) * (881596362586787042141079228426699938565119796091394817904578788355372805932642933008921705795663504155192231560553212890625 : Int) = (392253225815961798121229835663374184033095336822110937199116169366912428946367432452645745375227737091940512910849 : Int) * 227099318896930344301657052654404239168734076230488159456480330471540958838616049067809635812890625 * 3881985938438247788148225 := rfl
  have hBridge15 : (q11EdgeS001G009082P03LogP4 * (q11EdgeS001G009082P03LogY ^ 2)) = N3.frac (392253225815961798121229835663374184033095336822110937199116169366912428946367432452645745375227737091940512910849) (881596362586787042141079228426699938565119796091394817904578788355372805932642933008921705795663504155192231560553212890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (881596362586787042141079228426699938565119796091394817904578788355372805932642933008921705795663504155192231560553212890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (881596362586787042141079228426699938565119796091394817904578788355372805932642933008921705795663504155192231560553212890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (392253225815961798121229835663374184033095336822110937199116169366912428946367432452645745375227737091940512910849 : Int) * 881596362586787042141079228426699938565119796091394817904578788355372805932642933008921705795663504155192231560553212890625 = (392253225815961798121229835663374184033095336822110937199116169366912428946367432452645745375227737091940512910849 : Int) * 881596362586787042141079228426699938565119796091394817904578788355372805932642933008921705795663504155192231560553212890625 := rfl
  have hBridge19 : (q11EdgeS001G009082P03LogP4 * (q11EdgeS001G009082P03LogY ^ 2)) = q11EdgeS001G009082P03LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G009082P03LogY ^ 2) 4 q11EdgeS001G009082P03LogP4 q11EdgeS001G009082P03LogP5 q11EdgeS001G009082P03LogP4_exact hBridge19
theorem q11EdgeS001G009082P03LogP6_exact : (q11EdgeS001G009082P03LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G009082P03LogP6 := by
  have hBridge1 : q11EdgeS001G009082P03LogP6 = N3.frac (20524842282820806275719634126631024717686295422746149803871364605145534747204459358193165815408375101548309716369752997480234186294215681) (3422344682940214258135462976986156290367368382561669288897525188765626825330491322135019266986096945085644543134811395041726184159922492168212890625) := rfl
  have hBridge2 : q11EdgeS001G009082P03LogP5 = N3.frac (392253225815961798121229835663374184033095336822110937199116169366912428946367432452645745375227737091940512910849) (881596362586787042141079228426699938565119796091394817904578788355372805932642933008921705795663504155192231560553212890625) := rfl
  have hBridge3 : q11EdgeS001G009082P03LogY = N3.frac (-228747655937) (1970275599615) := rfl
  have hInt4 : (1970275599615 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1970275599615 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3881985938438247788148225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-228747655937 : Int) * (-228747655937 : Int) * (3881985938438247788148225 : Int) = (52325490096672131347969 : Int) * 1970275599615 * 1970275599615 := rfl
  have hBridge8 : (q11EdgeS001G009082P03LogY * q11EdgeS001G009082P03LogY) = N3.frac (52325490096672131347969) (3881985938438247788148225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G009082P03LogY ^ 2) = (q11EdgeS001G009082P03LogY * q11EdgeS001G009082P03LogY) := pow_two q11EdgeS001G009082P03LogY
  have hBridge10 : (q11EdgeS001G009082P03LogY ^ 2) = N3.frac (52325490096672131347969) (3881985938438247788148225) := hBridge9.trans hBridge8
  have hInt11 : (881596362586787042141079228426699938565119796091394817904578788355372805932642933008921705795663504155192231560553212890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3881985938438247788148225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3422344682940214258135462976986156290367368382561669288897525188765626825330491322135019266986096945085644543134811395041726184159922492168212890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (392253225815961798121229835663374184033095336822110937199116169366912428946367432452645745375227737091940512910849 : Int) * (52325490096672131347969 : Int) * (3422344682940214258135462976986156290367368382561669288897525188765626825330491322135019266986096945085644543134811395041726184159922492168212890625 : Int) = (20524842282820806275719634126631024717686295422746149803871364605145534747204459358193165815408375101548309716369752997480234186294215681 : Int) * 881596362586787042141079228426699938565119796091394817904578788355372805932642933008921705795663504155192231560553212890625 * 3881985938438247788148225 := rfl
  have hBridge15 : (q11EdgeS001G009082P03LogP5 * (q11EdgeS001G009082P03LogY ^ 2)) = N3.frac (20524842282820806275719634126631024717686295422746149803871364605145534747204459358193165815408375101548309716369752997480234186294215681) (3422344682940214258135462976986156290367368382561669288897525188765626825330491322135019266986096945085644543134811395041726184159922492168212890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3422344682940214258135462976986156290367368382561669288897525188765626825330491322135019266986096945085644543134811395041726184159922492168212890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3422344682940214258135462976986156290367368382561669288897525188765626825330491322135019266986096945085644543134811395041726184159922492168212890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (20524842282820806275719634126631024717686295422746149803871364605145534747204459358193165815408375101548309716369752997480234186294215681 : Int) * 3422344682940214258135462976986156290367368382561669288897525188765626825330491322135019266986096945085644543134811395041726184159922492168212890625 = (20524842282820806275719634126631024717686295422746149803871364605145534747204459358193165815408375101548309716369752997480234186294215681 : Int) * 3422344682940214258135462976986156290367368382561669288897525188765626825330491322135019266986096945085644543134811395041726184159922492168212890625 := rfl
  have hBridge19 : (q11EdgeS001G009082P03LogP5 * (q11EdgeS001G009082P03LogY ^ 2)) = q11EdgeS001G009082P03LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G009082P03LogY ^ 2) 5 q11EdgeS001G009082P03LogP5 q11EdgeS001G009082P03LogP6 q11EdgeS001G009082P03LogP5_exact hBridge19
def q11EdgeS001G009082P03LogPositive : QI := ⟨((633892604481 : Rat) / 549755813888), ((1267785208967 : Rat) / 1099511627776)⟩
theorem q11EdgeS001G009082P03LogPositive_exact : logPos q11EdgeS001G009082P03LogArgument q11EdgeS001G009082P03LogK = q11EdgeS001G009082P03LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G009082P03LogArgument q11EdgeS001G009082P03LogK q11EdgeS001G009082P03LogDown q11EdgeS001G009082P03LogUp q11EdgeS001G009082P03LogY q11EdgeS001G009082P03LogH0 q11EdgeS001G009082P03LogP6 q11EdgeS001G009082P03LogPositive
    q11EdgeS001G009082P03LogDown_exact q11EdgeS001G009082P03LogUp_exact q11EdgeS001G009082P03LogY_exact q11EdgeS001G009082P03LogH0_exact q11EdgeS001G009082P03LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G009082P03LogDown = N3.frac (870763971839) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G009082P03LogUp = N3.frac (3401421765) (4294967296) := rfl
  have hBridge6 : q11EdgeS001G009082P03LogY = N3.frac (-228747655937) (1970275599615) := rfl
  have hBridge7 : q11EdgeS001G009082P03LogH0 = N3.frac (22730136571211403495689443064427939976368012703569978405502020494218129375124693480167150365871935604255817047499687120955956) (22627639973060867414954366862951965089838074766345800326217522234454568685604501947228990448755363273316600610054199130859375) := rfl
  have hBridge8 : q11EdgeS001G009082P03LogP6 = N3.frac (20524842282820806275719634126631024717686295422746149803871364605145534747204459358193165815408375101548309716369752997480234186294215681) (3422344682940214258135462976986156290367368382561669288897525188765626825330491322135019266986096945085644543134811395041726184159922492168212890625) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (870763971839 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 870763971838 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G009082P03LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1970275599615 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1970275599614 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-228747655937 : Int) * 1 < (0 : Int) * 1970275599615 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 228747655936 rfl
  have hBridge16 : q11EdgeS001G009082P03LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS001G009082P03LogY) = N3.frac (228747655937) (1970275599615) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-228747655937) (1970275599615))
  have hInt18 : (1970275599615 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (22627639973060867414954366862951965089838074766345800326217522234454568685604501947228990448755363273316600610054199130859375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (44582686915794842992891230188765369546323260103519172760175291225409569929505612492820034244132581303781014396708011990202566928369140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-228747655937 : Int) * (22730136571211403495689443064427939976368012703569978405502020494218129375124693480167150365871935604255817047499687120955956 : Int) * (44582686915794842992891230188765369546323260103519172760175291225409569929505612492820034244132581303781014396708011990202566928369140625 : Int) = (-5199465459792487026122847784704913337443918080808670591904296051769731356128776190673862445142217192606529830912277615659583125618910772 : Int) * 1970275599615 * 22627639973060867414954366862951965089838074766345800326217522234454568685604501947228990448755363273316600610054199130859375 := rfl
  have hBridge22 : (q11EdgeS001G009082P03LogY * q11EdgeS001G009082P03LogH0) = N3.frac (-5199465459792487026122847784704913337443918080808670591904296051769731356128776190673862445142217192606529830912277615659583125618910772) (44582686915794842992891230188765369546323260103519172760175291225409569929505612492820034244132581303781014396708011990202566928369140625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (44582686915794842992891230188765369546323260103519172760175291225409569929505612492820034244132581303781014396708011990202566928369140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (44582686915794842992891230188765369546323260103519172760175291225409569929505612492820034244132581303781014396708011990202566928369140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-5199465459792487026122847784704913337443918080808670591904296051769731356128776190673862445142217192606529830912277615659583125618910772 : Int) * (44582686915794842992891230188765369546323260103519172760175291225409569929505612492820034244132581303781014396708011990202566928369140625 : Int) = (-10398930919584974052245695569409826674887836161617341183808592103539462712257552381347724890284434385213059661824555231319166251237821544 : Int) * 1 * 44582686915794842992891230188765369546323260103519172760175291225409569929505612492820034244132581303781014396708011990202566928369140625 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS001G009082P03LogY * q11EdgeS001G009082P03LogH0)) = N3.frac (-10398930919584974052245695569409826674887836161617341183808592103539462712257552381347724890284434385213059661824555231319166251237821544) (44582686915794842992891230188765369546323260103519172760175291225409569929505612492820034244132581303781014396708011990202566928369140625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1970275599615 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (3422344682940214258135462976986156290367368382561669288897525188765626825330491322135019266986096945085644543134811395041726184159922492168212890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (6742962222269237708644421708877032030557670788581285667897902103584761454979362660262129208250609932347138029753693253145771695440337203308650794519144287109375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (228747655937 : Int) * (20524842282820806275719634126631024717686295422746149803871364605145534747204459358193165815408375101548309716369752997480234186294215681 : Int) * (6742962222269237708644421708877032030557670788581285667897902103584761454979362660262129208250609932347138029753693253145771695440337203308650794519144287109375 : Int) = (4695009560671883439783245224274117131071047264062474239027426941304510642165403941860070135927825040877210186984062315341283037604614409650658148097 : Int) * 1970275599615 * 3422344682940214258135462976986156290367368382561669288897525188765626825330491322135019266986096945085644543134811395041726184159922492168212890625 := rfl
  have hBridge32 : ((-q11EdgeS001G009082P03LogY) * q11EdgeS001G009082P03LogP6) = N3.frac (4695009560671883439783245224274117131071047264062474239027426941304510642165403941860070135927825040877210186984062315341283037604614409650658148097) (6742962222269237708644421708877032030557670788581285667897902103584761454979362660262129208250609932347138029753693253145771695440337203308650794519144287109375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1970275599615 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1970275599615 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3881985938438247788148225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-228747655937 : Int) * (-228747655937 : Int) * (3881985938438247788148225 : Int) = (52325490096672131347969 : Int) * 1970275599615 * 1970275599615 := rfl
  have hBridge37 : (q11EdgeS001G009082P03LogY * q11EdgeS001G009082P03LogY) = N3.frac (52325490096672131347969) (3881985938438247788148225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS001G009082P03LogY ^ 2) = (q11EdgeS001G009082P03LogY * q11EdgeS001G009082P03LogY) := pow_two q11EdgeS001G009082P03LogY
  have hBridge39 : (q11EdgeS001G009082P03LogY ^ 2) = N3.frac (52325490096672131347969) (3881985938438247788148225) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3881985938438247788148225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3881985938438247788148225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3881985938438247788148225 - (52325490096672131347969 : Int) * 1) * (3881985938438247788148225 : Int) = (3829660448341575656800256 : Int) * 1 * 3881985938438247788148225 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS001G009082P03LogY ^ 2)) = N3.frac (3829660448341575656800256) (3881985938438247788148225) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (6742962222269237708644421708877032030557670788581285667897902103584761454979362660262129208250609932347138029753693253145771695440337203308650794519144287109375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3881985938438247788148225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (6652073484242141971068634767942017644135776322584630041255959423416955614989413555714195451812338880720934946322447526506289492209457969220219725414400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3829660448341575656800256 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (4695009560671883439783245224274117131071047264062474239027426941304510642165403941860070135927825040877210186984062315341283037604614409650658148097 : Int) * 3881985938438247788148225 * (6652073484242141971068634767942017644135776322584630041255959423416955614989413555714195451812338880720934946322447526506289492209457969220219725414400000000000 : Int) = (4695009560671883439783245224274117131071047264062474239027426941304510642165403941860070135927825040877210186984062315341283037604614409650658148097 : Int) * 6742962222269237708644421708877032030557670788581285667897902103584761454979362660262129208250609932347138029753693253145771695440337203308650794519144287109375 * (3829660448341575656800256 : Int) := rfl
  have hBridge50 : (((-q11EdgeS001G009082P03LogY) * q11EdgeS001G009082P03LogP6) / ((1 : Rat) - (q11EdgeS001G009082P03LogY ^ 2))) = N3.frac (4695009560671883439783245224274117131071047264062474239027426941304510642165403941860070135927825040877210186984062315341283037604614409650658148097) (6652073484242141971068634767942017644135776322584630041255959423416955614989413555714195451812338880720934946322447526506289492209457969220219725414400000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (6652073484242141971068634767942017644135776322584630041255959423416955614989413555714195451812338880720934946322447526506289492209457969220219725414400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (3326036742121070985534317383971008822067888161292315020627979711708477807494706777857097725906169440360467473161223763253144746104728984610109862707200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (4695009560671883439783245224274117131071047264062474239027426941304510642165403941860070135927825040877210186984062315341283037604614409650658148097 : Int) * (3326036742121070985534317383971008822067888161292315020627979711708477807494706777857097725906169440360467473161223763253144746104728984610109862707200000000000 : Int) = (4695009560671883439783245224274117131071047264062474239027426941304510642165403941860070135927825040877210186984062315341283037604614409650658148097 : Int) * 1 * 6652073484242141971068634767942017644135776322584630041255959423416955614989413555714195451812338880720934946322447526506289492209457969220219725414400000000000 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS001G009082P03LogY) * q11EdgeS001G009082P03LogP6) / ((1 : Rat) - (q11EdgeS001G009082P03LogY ^ 2)))) = N3.frac (4695009560671883439783245224274117131071047264062474239027426941304510642165403941860070135927825040877210186984062315341283037604614409650658148097) (3326036742121070985534317383971008822067888161292315020627979711708477807494706777857097725906169440360467473161223763253144746104728984610109862707200000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS001G009082P03LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS001G009082P03LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS001G009082P03LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS001G009082P03LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (4294967296 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((3401421765 : Int) * 1099511627776 - (870763971839 : Int) * 4294967296) * (1099511627776 : Int) = (1 : Int) * 4294967296 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS001G009082P03LogUp - q11EdgeS001G009082P03LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (870763971839 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (870763971839 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (870763971839 : Int) = (1 : Int) * 1099511627776 * (870763971839 : Int) := rfl
  have hBridge77 : ((q11EdgeS001G009082P03LogUp - q11EdgeS001G009082P03LogDown) / q11EdgeS001G009082P03LogDown) = N3.frac (1) (870763971839) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (44582686915794842992891230188765369546323260103519172760175291225409569929505612492820034244132581303781014396708011990202566928369140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (3326036742121070985534317383971008822067888161292315020627979711708477807494706777857097725906169440360467473161223763253144746104728984610109862707200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (51220965828664493177228487713153535859845477683901651317670887560310558235418484378999304978955009381551199086682845954098429090012826362995691885690880000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-10398930919584974052245695569409826674887836161617341183808592103539462712257552381347724890284434385213059661824555231319166251237821544 : Int) * 3326036742121070985534317383971008822067888161292315020627979711708477807494706777857097725906169440360467473161223763253144746104728984610109862707200000000000 - (4695009560671883439783245224274117131071047264062474239027426941304510642165403941860070135927825040877210186984062315341283037604614409650658148097 : Int) * 44582686915794842992891230188765369546323260103519172760175291225409569929505612492820034244132581303781014396708011990202566928369140625) * (51220965828664493177228487713153535859845477683901651317670887560310558235418484378999304978955009381551199086682845954098429090012826362995691885690880000000000 : Int) = (-11947312334403562755795153061584615971995227629027936786291742723084027745565007581201122395198953770222055287070905805390281981500574790051089699544612229935273 : Int) * 44582686915794842992891230188765369546323260103519172760175291225409569929505612492820034244132581303781014396708011990202566928369140625 * 3326036742121070985534317383971008822067888161292315020627979711708477807494706777857097725906169440360467473161223763253144746104728984610109862707200000000000 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS001G009082P03LogY * q11EdgeS001G009082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS001G009082P03LogY) * q11EdgeS001G009082P03LogP6) / ((1 : Rat) - (q11EdgeS001G009082P03LogY ^ 2))))) = N3.frac (-11947312334403562755795153061584615971995227629027936786291742723084027745565007581201122395198953770222055287070905805390281981500574790051089699544612229935273) (51220965828664493177228487713153535859845477683901651317670887560310558235418484378999304978955009381551199086682845954098429090012826362995691885690880000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS001G009082P03LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (51220965828664493177228487713153535859845477683901651317670887560310558235418484378999304978955009381551199086682845954098429090012826362995691885690880000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (2501023722102758455919359751618824993156517465034260318245648806655788976338793182568325438425537567458554642904435837602462357910782537255649017856000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-11947312334403562755795153061584615971995227629027936786291742723084027745565007581201122395198953770222055287070905805390281981500574790051089699544612229935273 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 51220965828664493177228487713153535859845477683901651317670887560310558235418484378999304978955009381551199086682845954098429090012826362995691885690880000000000) * (2501023722102758455919359751618824993156517465034260318245648806655788976338793182568325438425537567458554642904435837602462357910782537255649017856000000000000000000000 : Int) = (2883790222899835429062179041332949733723817739814860719000143279868632850298311187140650296347958411899769670946500127810799663802330158046429798366164761789251903946779 : Int) * 51220965828664493177228487713153535859845477683901651317670887560310558235418484378999304978955009381551199086682845954098429090012826362995691885690880000000000 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS001G009082P03LogY * q11EdgeS001G009082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS001G009082P03LogY) * q11EdgeS001G009082P03LogP6) / ((1 : Rat) - (q11EdgeS001G009082P03LogY ^ 2))))) + ((q11EdgeS001G009082P03LogK : Rat) * L2.lo)) = N3.frac (2883790222899835429062179041332949733723817739814860719000143279868632850298311187140650296347958411899769670946500127810799663802330158046429798366164761789251903946779) (2501023722102758455919359751618824993156517465034260318245648806655788976338793182568325438425537567458554642904435837602462357910782537255649017856000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (44582686915794842992891230188765369546323260103519172760175291225409569929505612492820034244132581303781014396708011990202566928369140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (3326036742121070985534317383971008822067888161292315020627979711708477807494706777857097725906169440360467473161223763253144746104728984610109862707200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (256104829143322465886142438565767679299227388419508256588354437801552791177092421894996524894775046907755995433414229770492145450064131814978459428454400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-10398930919584974052245695569409826674887836161617341183808592103539462712257552381347724890284434385213059661824555231319166251237821544 : Int) * 3326036742121070985534317383971008822067888161292315020627979711708477807494706777857097725906169440360467473161223763253144746104728984610109862707200000000000 + (4695009560671883439783245224274117131071047264062474239027426941304510642165403941860070135927825040877210186984062315341283037604614409650658148097 : Int) * 44582686915794842992891230188765369546323260103519172760175291225409569929505612492820034244132581303781014396708011990202566928369140625) * (256104829143322465886142438565767679299227388419508256588354437801552791177092421894996524894775046907755995433414229770492145450064131814978459428454400000000000 : Int) = (-59736561671294782306632295258196460095437924106954742652793092582609914978864143267112139768948318050177391379059438658155864310940316362464337878636859794869427 : Int) * 44582686915794842992891230188765369546323260103519172760175291225409569929505612492820034244132581303781014396708011990202566928369140625 * 3326036742121070985534317383971008822067888161292315020627979711708477807494706777857097725906169440360467473161223763253144746104728984610109862707200000000000 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS001G009082P03LogY * q11EdgeS001G009082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS001G009082P03LogY) * q11EdgeS001G009082P03LogP6) / ((1 : Rat) - (q11EdgeS001G009082P03LogY ^ 2))))) = N3.frac (-59736561671294782306632295258196460095437924106954742652793092582609914978864143267112139768948318050177391379059438658155864310940316362464337878636859794869427) (256104829143322465886142438565767679299227388419508256588354437801552791177092421894996524894775046907755995433414229770492145450064131814978459428454400000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (256104829143322465886142438565767679299227388419508256588354437801552791177092421894996524894775046907755995433414229770492145450064131814978459428454400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (870763971839 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (256104829143322465886142438565767679299227388419508256588354437801552791177092421894996524894775046907755995433414229770492145450064131814978459428454400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-59736561671294782306632295258196460095437924106954742652793092582609914978864143267112139768948318050177391379059438658155864310940316362464337878636859794869427 : Int) * 870763971839 + (1 : Int) * 256104829143322465886142438565767679299227388419508256588354437801552791177092421894996524894775046907755995433414229770492145450064131814978459428454400000000000) * (256104829143322465886142438565767679299227388419508256588354437801552791177092421894996524894775046907755995433414229770492145450064131814978459428454400000000000 : Int) = (-59736561671000667210663815069012578990829736967649046254679224159164523218930073711319266863570867428391049721580577093259250809665545064100029449427259794869427 : Int) * 256104829143322465886142438565767679299227388419508256588354437801552791177092421894996524894775046907755995433414229770492145450064131814978459428454400000000000 * 870763971839 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS001G009082P03LogY * q11EdgeS001G009082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS001G009082P03LogY) * q11EdgeS001G009082P03LogP6) / ((1 : Rat) - (q11EdgeS001G009082P03LogY ^ 2))))) + ((q11EdgeS001G009082P03LogUp - q11EdgeS001G009082P03LogDown) / q11EdgeS001G009082P03LogDown)) = N3.frac (-59736561671000667210663815069012578990829736967649046254679224159164523218930073711319266863570867428391049721580577093259250809665545064100029449427259794869427) (256104829143322465886142438565767679299227388419508256588354437801552791177092421894996524894775046907755995433414229770492145450064131814978459428454400000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS001G009082P03LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (256104829143322465886142438565767679299227388419508256588354437801552791177092421894996524894775046907755995433414229770492145450064131814978459428454400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (2501023722102758455919359751618824993156517465034260318245648806655788976338793182568325438425537567458554642904435837602462357910782537255649017856000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-59736561671000667210663815069012578990829736967649046254679224159164523218930073711319266863570867428391049721580577093259250809665545064100029449427259794869427 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 256104829143322465886142438565767679299227388419508256588354437801552791177092421894996524894775046907755995433414229770492145450064131814978459428454400000000000) * (2501023722102758455919359751618824993156517465034260318245648806655788976338793182568325438425537567458554642904435837602462357910782537255649017856000000000000000000000 : Int) = (2883790222909768501023352477829015610685914283317030377548756016519947616138854869467695713289150660596148770200049952298179264277956694625496237225500011969299705888741 : Int) * 256104829143322465886142438565767679299227388419508256588354437801552791177092421894996524894775046907755995433414229770492145450064131814978459428454400000000000 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS001G009082P03LogY * q11EdgeS001G009082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS001G009082P03LogY) * q11EdgeS001G009082P03LogP6) / ((1 : Rat) - (q11EdgeS001G009082P03LogY ^ 2))))) + ((q11EdgeS001G009082P03LogUp - q11EdgeS001G009082P03LogDown) / q11EdgeS001G009082P03LogDown)) + ((q11EdgeS001G009082P03LogK : Rat) * L2.hi)) = N3.frac (2883790222909768501023352477829015610685914283317030377548756016519947616138854869467695713289150660596148770200049952298179264277956694625496237225500011969299705888741) (2501023722102758455919359751618824993156517465034260318245648806655788976338793182568325438425537567458554642904435837602462357910782537255649017856000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (2501023722102758455919359751618824993156517465034260318245648806655788976338793182568325438425537567458554642904435837602462357910782537255649017856000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1267785208962 : Int) * 2501023722102758455919359751618824993156517465034260318245648806655788976338793182568325438425537567458554642904435837602462357910782537255649017856000000000000000000000 ≤ (2883790222899835429062179041332949733723817739814860719000143279868632850298311187140650296347958411899769670946500127810799663802330158046429798366164761789251903946779 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 147276536333886326218284788416890744320507966404775232212672900549671887521884599980132324642770232766771167885148189872904827811831669394253291639647169830177162133504 rfl
  have hInt115 : (2883790222899835429062179041332949733723817739814860719000143279868632850298311187140650296347958411899769670946500127810799663802330158046429798366164761789251903946779 : Int) * 1099511627776 < ((1267785208962 : Int)+1) * 2501023722102758455919359751618824993156517465034260318245648806655788976338793182568325438425537567458554642904435837602462357910782537255649017856000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2353747185768872129701074963201934248836009498629485086032975906106117088816908582588193113782767334691783475019287647729557530098950867861395726216352830169822837866495 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS001G009082P03LogY * q11EdgeS001G009082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS001G009082P03LogY) * q11EdgeS001G009082P03LogP6) / ((1 : Rat) - (q11EdgeS001G009082P03LogY ^ 2))))) + ((q11EdgeS001G009082P03LogK : Rat) * L2.lo))) = N3.frac (1267785208962) 1099511627776 := root129_rdn_cert (1267785208962 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (2501023722102758455919359751618824993156517465034260318245648806655788976338793182568325438425537567458554642904435837602462357910782537255649017856000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1267785208967 : Int)-1) * 2501023722102758455919359751618824993156517465034260318245648806655788976338793182568325438425537567458554642904435837602462357910782537255649017856000000000000000000000 < (2883790222909768501023352477829015610685914283317030377548756016519947616138854869467695713289150660596148770200049952298179264277956694625496237225500011969299705888741 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1064709768768802335382003980665299171428195164771037661363191193806980994409461839397726801250217380387786664705254127235732443679248237050938838976202960527669661270015 rfl
  have hInt119 : (2883790222909768501023352477829015610685914283317030377548756016519947616138854869467695713289150660596148770200049952298179264277956694625496237225500011969299705888741 : Int) * 1099511627776 ≤ (1267785208967 : Int) * 2501023722102758455919359751618824993156517465034260318245648806655788976338793182568325438425537567458554642904435837602462357910782537255649017856000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1436313953333956120537355770953525821728322300263222656882457612848807981929331343170598637175320187070767978199181710366729914231534300204710178879797039472330338729984 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS001G009082P03LogY * q11EdgeS001G009082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS001G009082P03LogY) * q11EdgeS001G009082P03LogP6) / ((1 : Rat) - (q11EdgeS001G009082P03LogY ^ 2))))) + ((q11EdgeS001G009082P03LogUp - q11EdgeS001G009082P03LogDown) / q11EdgeS001G009082P03LogDown)) + ((q11EdgeS001G009082P03LogK : Rat) * L2.hi))) = N3.frac (1267785208967) 1099511627776 := root129_rup_cert (1267785208967 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS001G009082P03LogPositive.lo = N3.frac (633892604481) (549755813888) := rfl
  have hBridge122 : q11EdgeS001G009082P03LogPositive.hi = N3.frac (1267785208967) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1267785208962 : Int) * 549755813888 = (633892604481 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS001G009082P03LogY * q11EdgeS001G009082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS001G009082P03LogY) * q11EdgeS001G009082P03LogP6) / ((1 : Rat) - (q11EdgeS001G009082P03LogY ^ 2))))) + ((q11EdgeS001G009082P03LogK : Rat) * L2.lo))) = q11EdgeS001G009082P03LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1267785208967 : Int) * 1099511627776 = (1267785208967 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS001G009082P03LogY * q11EdgeS001G009082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS001G009082P03LogY) * q11EdgeS001G009082P03LogP6) / ((1 : Rat) - (q11EdgeS001G009082P03LogY ^ 2))))) + ((q11EdgeS001G009082P03LogUp - q11EdgeS001G009082P03LogDown) / q11EdgeS001G009082P03LogDown)) + ((q11EdgeS001G009082P03LogK : Rat) * L2.hi))) = q11EdgeS001G009082P03LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS001G009082P03LogValue : QI := ⟨((633892604481 : Rat) / 549755813888), ((1267785208967 : Rat) / 1099511627776)⟩
theorem q11EdgeS001G009082P03LogValue_exact : logI q11EdgeS001G009082P03LogArgument = q11EdgeS001G009082P03LogValue := by
  refine q11LogI082_exact q11EdgeS001G009082P03LogArgument q11EdgeS001G009082P03LogK q11EdgeS001G009082P03LogPositive q11EdgeS001G009082P03LogValue q11EdgeS001G009082P03LogK_exact q11EdgeS001G009082P03LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G009082P03LogArgument = N3.frac (4964013386617140392767963796556753537628801) (1567012019196182647394465542493167876562500) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1567012019196182647394465542493167876562500 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1567012019196182647394465542493167876562499 rfl
  have hInt7 : (0 : Int) * 1567012019196182647394465542493167876562500 < (4964013386617140392767963796556753537628801 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4964013386617140392767963796556753537628800 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G009082P03LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G009082P03LogPositive.lo = N3.frac (633892604481) (549755813888) := rfl
  have hBridge10 : q11EdgeS001G009082P03LogPositive.hi = N3.frac (1267785208967) (1099511627776) := rfl
  have hBridge11 : q11EdgeS001G009082P03LogValue.lo = N3.frac (633892604481) (549755813888) := rfl
  have hBridge12 : q11EdgeS001G009082P03LogValue.hi = N3.frac (1267785208967) (1099511627776) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (633892604481 : Int) * 549755813888 = (633892604481 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS001G009082P03LogPositive.lo = q11EdgeS001G009082P03LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1267785208967 : Int) * 1099511627776 = (1267785208967 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS001G009082P03LogPositive.hi = q11EdgeS001G009082P03LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G009082P03AtanMagnitude : Rat := ((2225351921665062865599 : Rat) / 108729992912500000000)
def q11EdgeS001G009082P03AtanReduced : Rat := ((108729992912500000000 : Rat) / 2225351921665062865599)
def q11EdgeS001G009082P03AtanRatio : Rat := ((108729992912500000000 : Rat) / 2225351921665062865599)
def q11EdgeS001G009082P03AtanDown : Rat := ((53721791295 : Rat) / 1099511627776)
def q11EdgeS001G009082P03AtanUp : Rat := ((839402989 : Rat) / 17179869184)
def q11EdgeS001G009082P03AtanIndex : Nat := 0
theorem q11EdgeS001G009082P03AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G009082P03AtanArgument = q11EdgeS001G009082P03AtanMagnitude := by
  have hBridge1 : q11EdgeS001G009082P03AtanArgument = N3.frac (2225351921665062865599) (108729992912500000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (108729992912500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 108729992912499999999 rfl
  have hInt5 : (0 : Int) * 108729992912500000000 ≤ (2225351921665062865599 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2225351921665062865599 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G009082P03AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G009082P03AtanMagnitude = N3.frac (2225351921665062865599) (108729992912500000000) := rfl
  have hInt8 : (108729992912500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (108729992912500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2225351921665062865599 : Int) * 108729992912500000000 = (2225351921665062865599 : Int) * 108729992912500000000 := rfl
  have hBridge11 : q11EdgeS001G009082P03AtanArgument = q11EdgeS001G009082P03AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G009082P03AtanReduced_exact : q11AtanPArg082 q11EdgeS001G009082P03AtanMagnitude = q11EdgeS001G009082P03AtanReduced := by
  have hBridge1 : q11EdgeS001G009082P03AtanMagnitude = N3.frac (2225351921665062865599) (108729992912500000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (108729992912500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 108729992912499999999 rfl
  have hInt5 : (1 : Int) * 108729992912500000000 < (2225351921665062865599 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2116621928752562865598 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G009082P03AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (108729992912500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (2225351921665062865599 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2225351921665062865599 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 108729992912500000000 * (2225351921665062865599 : Int) = (108729992912500000000 : Int) * 1 * (2225351921665062865599 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G009082P03AtanMagnitude) = N3.frac (108729992912500000000) (2225351921665062865599) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G009082P03AtanReduced = N3.frac (108729992912500000000) (2225351921665062865599) := rfl
  have hInt14 : (2225351921665062865599 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (2225351921665062865599 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (108729992912500000000 : Int) * 2225351921665062865599 = (108729992912500000000 : Int) * 2225351921665062865599 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G009082P03AtanMagnitude) = q11EdgeS001G009082P03AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G009082P03AtanIndex_exact : atIdx q11EdgeS001G009082P03AtanReduced = q11EdgeS001G009082P03AtanIndex := by
  have hBridge1 : q11EdgeS001G009082P03AtanReduced = N3.frac (108729992912500000000) (2225351921665062865599) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (2225351921665062865599 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2225351921665062865598 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (108729992912500000000 : Int) * 8 < (1 : Int) * 2225351921665062865599 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1355511978365062865598 rfl
  have hBridge13 : q11EdgeS001G009082P03AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS001G009082P03AtanIndex]
theorem q11EdgeS001G009082P03AtanRatio_exact : (q11EdgeS001G009082P03AtanReduced - (q11EdgeS001G009082P03AtanIndex : Rat) / 4) / (1 + q11EdgeS001G009082P03AtanReduced * ((q11EdgeS001G009082P03AtanIndex : Rat) / 4)) = q11EdgeS001G009082P03AtanRatio := by
  have hBridge1 : q11EdgeS001G009082P03AtanReduced = N3.frac (108729992912500000000) (2225351921665062865599) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS001G009082P03AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS001G009082P03AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS001G009082P03AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G009082P03AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (2225351921665062865599 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2225351921665062865599 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((108729992912500000000 : Int) * 1 - (0 : Int) * 2225351921665062865599) * (2225351921665062865599 : Int) = (108729992912500000000 : Int) * 2225351921665062865599 * 1 := rfl
  have hBridge16 : (q11EdgeS001G009082P03AtanReduced - ((q11EdgeS001G009082P03AtanIndex : Rat) / (4 : Rat))) = N3.frac (108729992912500000000) (2225351921665062865599) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (2225351921665062865599 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (108729992912500000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 2225351921665062865599 * 1 := rfl
  have hBridge22 : (q11EdgeS001G009082P03AtanReduced * ((q11EdgeS001G009082P03AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G009082P03AtanReduced * ((q11EdgeS001G009082P03AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2225351921665062865599 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2225351921665062865599 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (108729992912500000000 : Int) * 1 * (2225351921665062865599 : Int) = (108729992912500000000 : Int) * 2225351921665062865599 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G009082P03AtanReduced - ((q11EdgeS001G009082P03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G009082P03AtanReduced * ((q11EdgeS001G009082P03AtanIndex : Rat) / (4 : Rat))))) = N3.frac (108729992912500000000) (2225351921665062865599) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G009082P03AtanRatio = N3.frac (108729992912500000000) (2225351921665062865599) := rfl
  have hInt35 : (2225351921665062865599 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (2225351921665062865599 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (108729992912500000000 : Int) * 2225351921665062865599 = (108729992912500000000 : Int) * 2225351921665062865599 := rfl
  have hBridge38 : ((q11EdgeS001G009082P03AtanReduced - ((q11EdgeS001G009082P03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G009082P03AtanReduced * ((q11EdgeS001G009082P03AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G009082P03AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G009082P03AtanDown_exact : rdn q11EdgeS001G009082P03AtanRatio = q11EdgeS001G009082P03AtanDown := by
  have hBridge1 : q11EdgeS001G009082P03AtanRatio = N3.frac (108729992912500000000) (2225351921665062865599) := rfl
  have hInt2 : 0 < (2225351921665062865599 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (53721791295 : Int) * 2225351921665062865599 ≤ (108729992912500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1678121978835886839295 rfl
  have hInt4 : (108729992912500000000 : Int) * 1099511627776 < ((53721791295 : Int)+1) * 2225351921665062865599 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 547229942829176026303 rfl
  have hBridge5 : (rdn q11EdgeS001G009082P03AtanRatio) = N3.frac (53721791295) 1099511627776 := root129_rdn_cert (53721791295 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G009082P03AtanDown = N3.frac (53721791295) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (53721791295 : Int) * 1099511627776 = (53721791295 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G009082P03AtanRatio) = q11EdgeS001G009082P03AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G009082P03AtanUp_exact : rup q11EdgeS001G009082P03AtanRatio = q11EdgeS001G009082P03AtanUp := by
  have hBridge1 : q11EdgeS001G009082P03AtanRatio = N3.frac (108729992912500000000) (2225351921665062865599) := rfl
  have hInt2 : 0 < (2225351921665062865599 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((53721791296 : Int)-1) * 2225351921665062865599 < (108729992912500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1678121978835886839294 rfl
  have hInt4 : (108729992912500000000 : Int) * 1099511627776 ≤ (53721791296 : Int) * 2225351921665062865599 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 547229942829176026304 rfl
  have hBridge5 : (rup q11EdgeS001G009082P03AtanRatio) = N3.frac (53721791296) 1099511627776 := root129_rup_cert (53721791296 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G009082P03AtanUp = N3.frac (839402989) (17179869184) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (53721791296 : Int) * 17179869184 = (839402989 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G009082P03AtanRatio) = q11EdgeS001G009082P03AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G009082P03AtanH0 : Rat := ((198675244063606162671277605982103770923415688000752669035524990072150625719391012805017910228476131227906538944898768601977 : Rat) / (77 * 2 ^ 400))
def q11EdgeS001G009082P03AtanH1 : Rat := ((164235820841731857372224634736075429496006970094992953306465611909072570556663214369985170763275797 : Rat) / (231 * 2 ^ 320))
def q11EdgeS001G009082P03AtanH2 : Rat := ((135815667255674023345272200129387503631165091513395932519718608762658998877 : Rat) / (385 * 2 ^ 240))
def q11EdgeS001G009082P03AtanH3 : Rat := ((16046726005286042003747207712018439102069523227911 : Rat) / (77 * 2 ^ 160))
def q11EdgeS001G009082P03AtanH4 : Rat := ((13272209738021429081774711 : Rat) / (99 * 2 ^ 80))
def q11EdgeS001G009082P03AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G009082P03AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G009082P03AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G009082P03AtanP1 : Rat := ((2886030859943537777025 : Rat) / (1 * 2 ^ 80))
def q11EdgeS001G009082P03AtanP2 : Rat := ((8329174124546436164143085965623278617850625 : Rat) / (1 * 2 ^ 160))
def q11EdgeS001G009082P03AtanP3 : Rat := ((24038253561284214586119230252980230605899435878115868196006890625 : Rat) / (1 * 2 ^ 240))
def q11EdgeS001G009082P03AtanP4 : Rat := ((69375141597013891293895408998237341180063134562096380970391522043426035436894812890625 : Rat) / (1 * 2 ^ 320))
def q11EdgeS001G009082P03AtanP5 : Rat := ((200218799561934699409094684056826318410823724954862867446644164053907005407666464130511348220448626962890625 : Rat) / (1 * 2 ^ 400))
def q11EdgeS001G009082P03AtanP6 : Rat := ((577837634276593225294818233529524843799719723078926065707282921866158029470418118808496623872254049215539578724576172480712890625 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS001G009082P03AtanH6_exact : hsum (-q11EdgeS001G009082P03AtanDown ^ 2) 6 0 = q11EdgeS001G009082P03AtanH6 := by
  have hBridge1 : q11EdgeS001G009082P03AtanDown = N3.frac (53721791295) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (53721791295 : Int) * (53721791295 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2886030859943537777025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G009082P03AtanDown * q11EdgeS001G009082P03AtanDown) = N3.frac (2886030859943537777025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G009082P03AtanDown ^ 2) = (q11EdgeS001G009082P03AtanDown * q11EdgeS001G009082P03AtanDown) := pow_two q11EdgeS001G009082P03AtanDown
  have hBridge8 : (q11EdgeS001G009082P03AtanDown ^ 2) = N3.frac (2886030859943537777025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G009082P03AtanDown ^ 2)) = N3.frac (-2886030859943537777025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2886030859943537777025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G009082P03AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G009082P03AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G009082P03AtanH5_exact : hsum (-q11EdgeS001G009082P03AtanDown ^ 2) 5 1 = q11EdgeS001G009082P03AtanH5 := by
  have hBridge1 : q11EdgeS001G009082P03AtanDown = N3.frac (53721791295) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (53721791295 : Int) * (53721791295 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2886030859943537777025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G009082P03AtanDown * q11EdgeS001G009082P03AtanDown) = N3.frac (2886030859943537777025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G009082P03AtanDown ^ 2) = (q11EdgeS001G009082P03AtanDown * q11EdgeS001G009082P03AtanDown) := pow_two q11EdgeS001G009082P03AtanDown
  have hBridge8 : (q11EdgeS001G009082P03AtanDown ^ 2) = N3.frac (2886030859943537777025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G009082P03AtanDown ^ 2)) = N3.frac (-2886030859943537777025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2886030859943537777025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G009082P03AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G009082P03AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-2886030859943537777025 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G009082P03AtanDown ^ 2)) * q11EdgeS001G009082P03AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G009082P03AtanDown ^ 2)) * q11EdgeS001G009082P03AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G009082P03AtanDown ^ 2)) * q11EdgeS001G009082P03AtanH6)) = q11EdgeS001G009082P03AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G009082P03AtanDown ^ 2) 5 0 q11EdgeS001G009082P03AtanH6 q11EdgeS001G009082P03AtanH5 q11EdgeS001G009082P03AtanH6_exact hBridge33
private theorem root158SharedFracBridge_b572417939ab5a27 : q11EdgeS001G009082P03AtanH4 = N3.frac (13272209738021429081774711) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G009082P03AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G009082P03AtanH4_exact : hsum (-q11EdgeS001G009082P03AtanDown ^ 2) 4 2 = q11EdgeS001G009082P03AtanH4 := by
  have hBridge1 : q11EdgeS001G009082P03AtanDown = N3.frac (53721791295) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (53721791295 : Int) * (53721791295 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2886030859943537777025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G009082P03AtanDown * q11EdgeS001G009082P03AtanDown) = N3.frac (2886030859943537777025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G009082P03AtanDown ^ 2) = (q11EdgeS001G009082P03AtanDown * q11EdgeS001G009082P03AtanDown) := pow_two q11EdgeS001G009082P03AtanDown
  have hBridge8 : (q11EdgeS001G009082P03AtanDown ^ 2) = N3.frac (2886030859943537777025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G009082P03AtanDown ^ 2)) = N3.frac (-2886030859943537777025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2886030859943537777025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G009082P03AtanH4 = N3.frac (13272209738021429081774711) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_b572417939ab5a27
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G009082P03AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-2886030859943537777025 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-2886030859943537777025 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G009082P03AtanDown ^ 2)) * q11EdgeS001G009082P03AtanH5) = N3.frac (-2886030859943537777025) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-2886030859943537777025 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13272209738021429081774711 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G009082P03AtanDown ^ 2)) * q11EdgeS001G009082P03AtanH5)) = N3.frac (13272209738021429081774711) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13272209738021429081774711 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13272209738021429081774711 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G009082P03AtanDown ^ 2)) * q11EdgeS001G009082P03AtanH5)) = q11EdgeS001G009082P03AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G009082P03AtanDown ^ 2) 4 1 q11EdgeS001G009082P03AtanH5 q11EdgeS001G009082P03AtanH4 q11EdgeS001G009082P03AtanH5_exact hBridge33
private theorem root158SharedFracBridge_397002fa0037d7c0 : q11EdgeS001G009082P03AtanH3 = N3.frac (16046726005286042003747207712018439102069523227911) (((77 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G009082P03AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G009082P03AtanH3_exact : hsum (-q11EdgeS001G009082P03AtanDown ^ 2) 3 3 = q11EdgeS001G009082P03AtanH3 := by
  have hBridge1 : q11EdgeS001G009082P03AtanDown = N3.frac (53721791295) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (53721791295 : Int) * (53721791295 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2886030859943537777025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G009082P03AtanDown * q11EdgeS001G009082P03AtanDown) = N3.frac (2886030859943537777025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G009082P03AtanDown ^ 2) = (q11EdgeS001G009082P03AtanDown * q11EdgeS001G009082P03AtanDown) := pow_two q11EdgeS001G009082P03AtanDown
  have hBridge8 : (q11EdgeS001G009082P03AtanDown ^ 2) = N3.frac (2886030859943537777025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G009082P03AtanDown ^ 2)) = N3.frac (-2886030859943537777025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2886030859943537777025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G009082P03AtanH3 = N3.frac (16046726005286042003747207712018439102069523227911) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_397002fa0037d7c0
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G009082P03AtanH4 = N3.frac (13272209738021429081774711) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_b572417939ab5a27
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-2886030859943537777025 : Int) * (13272209738021429081774711 : Int) * (((11 * 2 ^ 160 : Nat) : Int) : Int) = (-4256000764841442356189349694382016306533534975 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G009082P03AtanDown ^ 2)) * q11EdgeS001G009082P03AtanH4) = N3.frac (-4256000764841442356189349694382016306533534975) (((11 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 160 : Nat) : Int) + (-4256000764841442356189349694382016306533534975 : Int) * 7) * (((77 * 2 ^ 160 : Nat) : Int) : Int) = (16046726005286042003747207712018439102069523227911 : Int) * 7 * ((11 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G009082P03AtanDown ^ 2)) * q11EdgeS001G009082P03AtanH4)) = N3.frac (16046726005286042003747207712018439102069523227911) (((77 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (16046726005286042003747207712018439102069523227911 : Int) * ((77 * 2 ^ 160 : Nat) : Int) = (16046726005286042003747207712018439102069523227911 : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G009082P03AtanDown ^ 2)) * q11EdgeS001G009082P03AtanH4)) = q11EdgeS001G009082P03AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G009082P03AtanDown ^ 2) 3 2 q11EdgeS001G009082P03AtanH4 q11EdgeS001G009082P03AtanH3 q11EdgeS001G009082P03AtanH4_exact hBridge33
private theorem root158SharedFracBridge_7da91176b153cf28 : q11EdgeS001G009082P03AtanH2 = N3.frac (135815667255674023345272200129387503631165091513395932519718608762658998877) (((385 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G009082P03AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G009082P03AtanH2_exact : hsum (-q11EdgeS001G009082P03AtanDown ^ 2) 2 4 = q11EdgeS001G009082P03AtanH2 := by
  have hBridge1 : q11EdgeS001G009082P03AtanDown = N3.frac (53721791295) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (53721791295 : Int) * (53721791295 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2886030859943537777025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G009082P03AtanDown * q11EdgeS001G009082P03AtanDown) = N3.frac (2886030859943537777025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G009082P03AtanDown ^ 2) = (q11EdgeS001G009082P03AtanDown * q11EdgeS001G009082P03AtanDown) := pow_two q11EdgeS001G009082P03AtanDown
  have hBridge8 : (q11EdgeS001G009082P03AtanDown ^ 2) = N3.frac (2886030859943537777025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G009082P03AtanDown ^ 2)) = N3.frac (-2886030859943537777025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2886030859943537777025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G009082P03AtanH2 = N3.frac (135815667255674023345272200129387503631165091513395932519718608762658998877) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_7da91176b153cf28
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G009082P03AtanH3 = N3.frac (16046726005286042003747207712018439102069523227911) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_397002fa0037d7c0
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-2886030859943537777025 : Int) * (16046726005286042003747207712018439102069523227911 : Int) * (((77 * 2 ^ 240 : Nat) : Int) : Int) = (-46311346452314006528341485563444417510233709205345451129013747374544775 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G009082P03AtanDown ^ 2)) * q11EdgeS001G009082P03AtanH3) = N3.frac (-46311346452314006528341485563444417510233709205345451129013747374544775) (((77 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 240 : Nat) : Int) + (-46311346452314006528341485563444417510233709205345451129013747374544775 : Int) * 5) * (((385 * 2 ^ 240 : Nat) : Int) : Int) = (135815667255674023345272200129387503631165091513395932519718608762658998877 : Int) * 5 * ((77 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G009082P03AtanDown ^ 2)) * q11EdgeS001G009082P03AtanH3)) = N3.frac (135815667255674023345272200129387503631165091513395932519718608762658998877) (((385 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (135815667255674023345272200129387503631165091513395932519718608762658998877 : Int) * ((385 * 2 ^ 240 : Nat) : Int) = (135815667255674023345272200129387503631165091513395932519718608762658998877 : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G009082P03AtanDown ^ 2)) * q11EdgeS001G009082P03AtanH3)) = q11EdgeS001G009082P03AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G009082P03AtanDown ^ 2) 2 3 q11EdgeS001G009082P03AtanH3 q11EdgeS001G009082P03AtanH2 q11EdgeS001G009082P03AtanH3_exact hBridge33
private theorem root158SharedFracBridge_95f714271e897e6c : q11EdgeS001G009082P03AtanH1 = N3.frac (164235820841731857372224634736075429496006970094992953306465611909072570556663214369985170763275797) (((231 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G009082P03AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G009082P03AtanH1_exact : hsum (-q11EdgeS001G009082P03AtanDown ^ 2) 1 5 = q11EdgeS001G009082P03AtanH1 := by
  have hBridge1 : q11EdgeS001G009082P03AtanDown = N3.frac (53721791295) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (53721791295 : Int) * (53721791295 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2886030859943537777025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G009082P03AtanDown * q11EdgeS001G009082P03AtanDown) = N3.frac (2886030859943537777025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G009082P03AtanDown ^ 2) = (q11EdgeS001G009082P03AtanDown * q11EdgeS001G009082P03AtanDown) := pow_two q11EdgeS001G009082P03AtanDown
  have hBridge8 : (q11EdgeS001G009082P03AtanDown ^ 2) = N3.frac (2886030859943537777025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G009082P03AtanDown ^ 2)) = N3.frac (-2886030859943537777025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2886030859943537777025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G009082P03AtanH1 = N3.frac (164235820841731857372224634736075429496006970094992953306465611909072570556663214369985170763275797) (((231 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_95f714271e897e6c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G009082P03AtanH2 = N3.frac (135815667255674023345272200129387503631165091513395932519718608762658998877) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_7da91176b153cf28
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((77 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-2886030859943537777025 : Int) * (135815667255674023345272200129387503631165091513395932519718608762658998877 : Int) * (((77 * 2 ^ 320 : Nat) : Int) : Int) = (-78393641392739657397345546326694442800426042156436659818863964412782776148702660594303310280185 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G009082P03AtanDown ^ 2)) * q11EdgeS001G009082P03AtanH2) = N3.frac (-78393641392739657397345546326694442800426042156436659818863964412782776148702660594303310280185) (((77 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((231 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 320 : Nat) : Int) + (-78393641392739657397345546326694442800426042156436659818863964412782776148702660594303310280185 : Int) * 3) * (((231 * 2 ^ 320 : Nat) : Int) : Int) = (164235820841731857372224634736075429496006970094992953306465611909072570556663214369985170763275797 : Int) * 3 * ((77 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G009082P03AtanDown ^ 2)) * q11EdgeS001G009082P03AtanH2)) = N3.frac (164235820841731857372224634736075429496006970094992953306465611909072570556663214369985170763275797) (((231 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((231 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt31 : (((231 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt32 : (164235820841731857372224634736075429496006970094992953306465611909072570556663214369985170763275797 : Int) * ((231 * 2 ^ 320 : Nat) : Int) = (164235820841731857372224634736075429496006970094992953306465611909072570556663214369985170763275797 : Int) * ((231 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G009082P03AtanDown ^ 2)) * q11EdgeS001G009082P03AtanH2)) = q11EdgeS001G009082P03AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G009082P03AtanDown ^ 2) 1 4 q11EdgeS001G009082P03AtanH2 q11EdgeS001G009082P03AtanH1 q11EdgeS001G009082P03AtanH2_exact hBridge33
private theorem root158SharedFracBridge_99e9f2bed119354e : q11EdgeS001G009082P03AtanH0 = N3.frac (198675244063606162671277605982103770923415688000752669035524990072150625719391012805017910228476131227906538944898768601977) (((77 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G009082P03AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G009082P03AtanH0_exact : hsum (-q11EdgeS001G009082P03AtanDown ^ 2) 0 6 = q11EdgeS001G009082P03AtanH0 := by
  have hBridge1 : q11EdgeS001G009082P03AtanDown = N3.frac (53721791295) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (53721791295 : Int) * (53721791295 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2886030859943537777025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G009082P03AtanDown * q11EdgeS001G009082P03AtanDown) = N3.frac (2886030859943537777025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G009082P03AtanDown ^ 2) = (q11EdgeS001G009082P03AtanDown * q11EdgeS001G009082P03AtanDown) := pow_two q11EdgeS001G009082P03AtanDown
  have hBridge8 : (q11EdgeS001G009082P03AtanDown ^ 2) = N3.frac (2886030859943537777025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G009082P03AtanDown ^ 2)) = N3.frac (-2886030859943537777025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2886030859943537777025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G009082P03AtanH0 = N3.frac (198675244063606162671277605982103770923415688000752669035524990072150625719391012805017910228476131227906538944898768601977) (((77 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_99e9f2bed119354e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G009082P03AtanH1 = N3.frac (164235820841731857372224634736075429496006970094992953306465611909072570556663214369985170763275797) (((231 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_95f714271e897e6c
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((231 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt22 : (((77 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-2886030859943537777025 : Int) * (164235820841731857372224634736075429496006970094992953306465611909072570556663214369985170763275797 : Int) * (((77 * 2 ^ 400 : Nat) : Int) : Int) = (-157996549085798732228170262128143399971658047097541452435780381479241175905759181464781974094481792658005297002788387975 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((231 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G009082P03AtanDown ^ 2)) * q11EdgeS001G009082P03AtanH1) = N3.frac (-157996549085798732228170262128143399971658047097541452435780381479241175905759181464781974094481792658005297002788387975) (((77 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((77 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 400 : Nat) : Int) + (-157996549085798732228170262128143399971658047097541452435780381479241175905759181464781974094481792658005297002788387975 : Int) * 1) * (((77 * 2 ^ 400 : Nat) : Int) : Int) = (198675244063606162671277605982103770923415688000752669035524990072150625719391012805017910228476131227906538944898768601977 : Int) * 1 * ((77 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G009082P03AtanDown ^ 2)) * q11EdgeS001G009082P03AtanH1)) = N3.frac (198675244063606162671277605982103770923415688000752669035524990072150625719391012805017910228476131227906538944898768601977) (((77 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (198675244063606162671277605982103770923415688000752669035524990072150625719391012805017910228476131227906538944898768601977 : Int) * ((77 * 2 ^ 400 : Nat) : Int) = (198675244063606162671277605982103770923415688000752669035524990072150625719391012805017910228476131227906538944898768601977 : Int) * ((77 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G009082P03AtanDown ^ 2)) * q11EdgeS001G009082P03AtanH1)) = q11EdgeS001G009082P03AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G009082P03AtanDown ^ 2) 0 5 q11EdgeS001G009082P03AtanH1 q11EdgeS001G009082P03AtanH0 q11EdgeS001G009082P03AtanH1_exact hBridge33
theorem q11EdgeS001G009082P03AtanP0_exact : (q11EdgeS001G009082P03AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G009082P03AtanP0 := by
  have hBridge1 : q11EdgeS001G009082P03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G009082P03AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_0e158694fe1f9214 : q11EdgeS001G009082P03AtanP1 = N3.frac (2886030859943537777025) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G009082P03AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G009082P03AtanP1_exact : (q11EdgeS001G009082P03AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G009082P03AtanP1 := by
  have hBridge1 : q11EdgeS001G009082P03AtanP1 = N3.frac (2886030859943537777025) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_0e158694fe1f9214
  have hBridge2 : q11EdgeS001G009082P03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G009082P03AtanDown = N3.frac (53721791295) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (53721791295 : Int) * (53721791295 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2886030859943537777025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G009082P03AtanDown * q11EdgeS001G009082P03AtanDown) = N3.frac (2886030859943537777025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G009082P03AtanDown ^ 2) = (q11EdgeS001G009082P03AtanDown * q11EdgeS001G009082P03AtanDown) := pow_two q11EdgeS001G009082P03AtanDown
  have hBridge10 : (q11EdgeS001G009082P03AtanDown ^ 2) = N3.frac (2886030859943537777025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (2886030859943537777025 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2886030859943537777025 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G009082P03AtanP0 * (q11EdgeS001G009082P03AtanDown ^ 2)) = N3.frac (2886030859943537777025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2886030859943537777025 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (2886030859943537777025 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G009082P03AtanP0 * (q11EdgeS001G009082P03AtanDown ^ 2)) = q11EdgeS001G009082P03AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G009082P03AtanDown ^ 2) 0 q11EdgeS001G009082P03AtanP0 q11EdgeS001G009082P03AtanP1 q11EdgeS001G009082P03AtanP0_exact hBridge19
private theorem root158SharedFracBridge_632f26e60dd7a9c5 : q11EdgeS001G009082P03AtanP2 = N3.frac (8329174124546436164143085965623278617850625) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G009082P03AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G009082P03AtanP2_exact : (q11EdgeS001G009082P03AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G009082P03AtanP2 := by
  have hBridge1 : q11EdgeS001G009082P03AtanP2 = N3.frac (8329174124546436164143085965623278617850625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_632f26e60dd7a9c5
  have hBridge2 : q11EdgeS001G009082P03AtanP1 = N3.frac (2886030859943537777025) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_0e158694fe1f9214
  have hBridge3 : q11EdgeS001G009082P03AtanDown = N3.frac (53721791295) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (53721791295 : Int) * (53721791295 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2886030859943537777025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G009082P03AtanDown * q11EdgeS001G009082P03AtanDown) = N3.frac (2886030859943537777025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G009082P03AtanDown ^ 2) = (q11EdgeS001G009082P03AtanDown * q11EdgeS001G009082P03AtanDown) := pow_two q11EdgeS001G009082P03AtanDown
  have hBridge10 : (q11EdgeS001G009082P03AtanDown ^ 2) = N3.frac (2886030859943537777025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2886030859943537777025 : Int) * (2886030859943537777025 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (8329174124546436164143085965623278617850625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G009082P03AtanP1 * (q11EdgeS001G009082P03AtanDown ^ 2)) = N3.frac (8329174124546436164143085965623278617850625) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (8329174124546436164143085965623278617850625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (8329174124546436164143085965623278617850625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G009082P03AtanP1 * (q11EdgeS001G009082P03AtanDown ^ 2)) = q11EdgeS001G009082P03AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G009082P03AtanDown ^ 2) 1 q11EdgeS001G009082P03AtanP1 q11EdgeS001G009082P03AtanP2 q11EdgeS001G009082P03AtanP1_exact hBridge19
private theorem root158SharedFracBridge_c1f80d57a19be898 : q11EdgeS001G009082P03AtanP3 = N3.frac (24038253561284214586119230252980230605899435878115868196006890625) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G009082P03AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G009082P03AtanP3_exact : (q11EdgeS001G009082P03AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G009082P03AtanP3 := by
  have hBridge1 : q11EdgeS001G009082P03AtanP3 = N3.frac (24038253561284214586119230252980230605899435878115868196006890625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_c1f80d57a19be898
  have hBridge2 : q11EdgeS001G009082P03AtanP2 = N3.frac (8329174124546436164143085965623278617850625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_632f26e60dd7a9c5
  have hBridge3 : q11EdgeS001G009082P03AtanDown = N3.frac (53721791295) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (53721791295 : Int) * (53721791295 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2886030859943537777025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G009082P03AtanDown * q11EdgeS001G009082P03AtanDown) = N3.frac (2886030859943537777025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G009082P03AtanDown ^ 2) = (q11EdgeS001G009082P03AtanDown * q11EdgeS001G009082P03AtanDown) := pow_two q11EdgeS001G009082P03AtanDown
  have hBridge10 : (q11EdgeS001G009082P03AtanDown ^ 2) = N3.frac (2886030859943537777025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (8329174124546436164143085965623278617850625 : Int) * (2886030859943537777025 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (24038253561284214586119230252980230605899435878115868196006890625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G009082P03AtanP2 * (q11EdgeS001G009082P03AtanDown ^ 2)) = N3.frac (24038253561284214586119230252980230605899435878115868196006890625) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (24038253561284214586119230252980230605899435878115868196006890625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (24038253561284214586119230252980230605899435878115868196006890625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G009082P03AtanP2 * (q11EdgeS001G009082P03AtanDown ^ 2)) = q11EdgeS001G009082P03AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G009082P03AtanDown ^ 2) 2 q11EdgeS001G009082P03AtanP2 q11EdgeS001G009082P03AtanP3 q11EdgeS001G009082P03AtanP2_exact hBridge19
private theorem root158SharedFracBridge_a0fa8f7b49038674 : q11EdgeS001G009082P03AtanP4 = N3.frac (69375141597013891293895408998237341180063134562096380970391522043426035436894812890625) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G009082P03AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G009082P03AtanP4_exact : (q11EdgeS001G009082P03AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G009082P03AtanP4 := by
  have hBridge1 : q11EdgeS001G009082P03AtanP4 = N3.frac (69375141597013891293895408998237341180063134562096380970391522043426035436894812890625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_a0fa8f7b49038674
  have hBridge2 : q11EdgeS001G009082P03AtanP3 = N3.frac (24038253561284214586119230252980230605899435878115868196006890625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_c1f80d57a19be898
  have hBridge3 : q11EdgeS001G009082P03AtanDown = N3.frac (53721791295) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (53721791295 : Int) * (53721791295 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2886030859943537777025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G009082P03AtanDown * q11EdgeS001G009082P03AtanDown) = N3.frac (2886030859943537777025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G009082P03AtanDown ^ 2) = (q11EdgeS001G009082P03AtanDown * q11EdgeS001G009082P03AtanDown) := pow_two q11EdgeS001G009082P03AtanDown
  have hBridge10 : (q11EdgeS001G009082P03AtanDown ^ 2) = N3.frac (2886030859943537777025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (24038253561284214586119230252980230605899435878115868196006890625 : Int) * (2886030859943537777025 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (69375141597013891293895408998237341180063134562096380970391522043426035436894812890625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G009082P03AtanP3 * (q11EdgeS001G009082P03AtanDown ^ 2)) = N3.frac (69375141597013891293895408998237341180063134562096380970391522043426035436894812890625) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (69375141597013891293895408998237341180063134562096380970391522043426035436894812890625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (69375141597013891293895408998237341180063134562096380970391522043426035436894812890625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G009082P03AtanP3 * (q11EdgeS001G009082P03AtanDown ^ 2)) = q11EdgeS001G009082P03AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G009082P03AtanDown ^ 2) 3 q11EdgeS001G009082P03AtanP3 q11EdgeS001G009082P03AtanP4 q11EdgeS001G009082P03AtanP3_exact hBridge19
private theorem root158SharedFracBridge_9738daffcf950ed9 : q11EdgeS001G009082P03AtanP5 = N3.frac (200218799561934699409094684056826318410823724954862867446644164053907005407666464130511348220448626962890625) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G009082P03AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G009082P03AtanP5_exact : (q11EdgeS001G009082P03AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G009082P03AtanP5 := by
  have hBridge1 : q11EdgeS001G009082P03AtanP5 = N3.frac (200218799561934699409094684056826318410823724954862867446644164053907005407666464130511348220448626962890625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_9738daffcf950ed9
  have hBridge2 : q11EdgeS001G009082P03AtanP4 = N3.frac (69375141597013891293895408998237341180063134562096380970391522043426035436894812890625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_a0fa8f7b49038674
  have hBridge3 : q11EdgeS001G009082P03AtanDown = N3.frac (53721791295) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (53721791295 : Int) * (53721791295 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2886030859943537777025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G009082P03AtanDown * q11EdgeS001G009082P03AtanDown) = N3.frac (2886030859943537777025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G009082P03AtanDown ^ 2) = (q11EdgeS001G009082P03AtanDown * q11EdgeS001G009082P03AtanDown) := pow_two q11EdgeS001G009082P03AtanDown
  have hBridge10 : (q11EdgeS001G009082P03AtanDown ^ 2) = N3.frac (2886030859943537777025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (69375141597013891293895408998237341180063134562096380970391522043426035436894812890625 : Int) * (2886030859943537777025 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (200218799561934699409094684056826318410823724954862867446644164053907005407666464130511348220448626962890625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G009082P03AtanP4 * (q11EdgeS001G009082P03AtanDown ^ 2)) = N3.frac (200218799561934699409094684056826318410823724954862867446644164053907005407666464130511348220448626962890625) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (200218799561934699409094684056826318410823724954862867446644164053907005407666464130511348220448626962890625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (200218799561934699409094684056826318410823724954862867446644164053907005407666464130511348220448626962890625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G009082P03AtanP4 * (q11EdgeS001G009082P03AtanDown ^ 2)) = q11EdgeS001G009082P03AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G009082P03AtanDown ^ 2) 4 q11EdgeS001G009082P03AtanP4 q11EdgeS001G009082P03AtanP5 q11EdgeS001G009082P03AtanP4_exact hBridge19
private theorem root158SharedFracBridge_64771ec0990032ea : q11EdgeS001G009082P03AtanP6 = N3.frac (577837634276593225294818233529524843799719723078926065707282921866158029470418118808496623872254049215539578724576172480712890625) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS001G009082P03AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G009082P03AtanP6_exact : (q11EdgeS001G009082P03AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G009082P03AtanP6 := by
  have hBridge1 : q11EdgeS001G009082P03AtanP6 = N3.frac (577837634276593225294818233529524843799719723078926065707282921866158029470418118808496623872254049215539578724576172480712890625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_64771ec0990032ea
  have hBridge2 : q11EdgeS001G009082P03AtanP5 = N3.frac (200218799561934699409094684056826318410823724954862867446644164053907005407666464130511348220448626962890625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_9738daffcf950ed9
  have hBridge3 : q11EdgeS001G009082P03AtanDown = N3.frac (53721791295) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (53721791295 : Int) * (53721791295 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2886030859943537777025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G009082P03AtanDown * q11EdgeS001G009082P03AtanDown) = N3.frac (2886030859943537777025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G009082P03AtanDown ^ 2) = (q11EdgeS001G009082P03AtanDown * q11EdgeS001G009082P03AtanDown) := pow_two q11EdgeS001G009082P03AtanDown
  have hBridge10 : (q11EdgeS001G009082P03AtanDown ^ 2) = N3.frac (2886030859943537777025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (200218799561934699409094684056826318410823724954862867446644164053907005407666464130511348220448626962890625 : Int) * (2886030859943537777025 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (577837634276593225294818233529524843799719723078926065707282921866158029470418118808496623872254049215539578724576172480712890625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G009082P03AtanP5 * (q11EdgeS001G009082P03AtanDown ^ 2)) = N3.frac (577837634276593225294818233529524843799719723078926065707282921866158029470418118808496623872254049215539578724576172480712890625) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (577837634276593225294818233529524843799719723078926065707282921866158029470418118808496623872254049215539578724576172480712890625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (577837634276593225294818233529524843799719723078926065707282921866158029470418118808496623872254049215539578724576172480712890625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G009082P03AtanP5 * (q11EdgeS001G009082P03AtanDown ^ 2)) = q11EdgeS001G009082P03AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G009082P03AtanDown ^ 2) 5 q11EdgeS001G009082P03AtanP5 q11EdgeS001G009082P03AtanP6 q11EdgeS001G009082P03AtanP5_exact hBridge19
def q11EdgeS001G009082P03AtanSeries : QI := ⟨((167740234546408952605574263520213626982397225590867073460631111061308757609419203060207478200038282228738470579820584687121734751467991461193236947975467660045 : Rat) / (1001 * 2 ^ 520)), ((167740234549533827684981381558393256955887743004511971586845479565472954583969092432542235321310988110456759901062974514259123515287462387020374259318528969971 : Rat) / (1001 * 2 ^ 520))⟩
def q11EdgeS001G009082P03AtanShifted : QI := ⟨((167740234546408952605574263520213626982397225590867073460631111061308757609419203060207478200038282228738470579820584687121734751467991461193236947975467660045 : Rat) / (1001 * 2 ^ 520)), ((167740234549533827684981381558393256955887743004511971586845479565472954583969092432542235321310988110456759901062974514259123515287462387020374259318528969971 : Rat) / (1001 * 2 ^ 520))⟩
def q11EdgeS001G009082P03AtanPositive : QI := ⟨((498700221947337082847190842838707360078424710141948698896258345348113121656598341287809616327698127597712161168898294682187704595165474381595347947847891135858521847047906173 : Rat) / (95462799072265625 * 2 ^ 520)), ((498700221947635094159350025786119515304677525785578353270612815633793207674355712635136522430615354403604628173864809255377256214034936563932635382074151531963998846883732611 : Rat) / (95462799072265625 * 2 ^ 520))⟩
def q11EdgeS001G009082P03AtanValue : QI := ⟨((836714861603 : Rat) / 549755813888), ((209178715401 : Rat) / 137438953472)⟩
private theorem root158SharedFracBridge_4d0eaf2b62efa95c : q11EdgeS001G009082P03AtanSeries.lo = N3.frac (167740234546408952605574263520213626982397225590867073460631111061308757609419203060207478200038282228738470579820584687121734751467991461193236947975467660045) (((1001 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G009082P03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_61a4726e9bf48f90 : q11EdgeS001G009082P03AtanSeries.hi = N3.frac (167740234549533827684981381558393256955887743004511971586845479565472954583969092432542235321310988110456759901062974514259123515287462387020374259318528969971) (((1001 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G009082P03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G009082P03AtanSeries_exact : atser q11EdgeS001G009082P03AtanRatio = q11EdgeS001G009082P03AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G009082P03AtanRatio q11EdgeS001G009082P03AtanDown q11EdgeS001G009082P03AtanUp q11EdgeS001G009082P03AtanH0 q11EdgeS001G009082P03AtanP6 q11EdgeS001G009082P03AtanSeries
    q11EdgeS001G009082P03AtanDown_exact q11EdgeS001G009082P03AtanUp_exact q11EdgeS001G009082P03AtanH0_exact q11EdgeS001G009082P03AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G009082P03AtanDown = N3.frac (53721791295) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G009082P03AtanUp = N3.frac (839402989) (17179869184) := rfl
  have hBridge6 : q11EdgeS001G009082P03AtanH0 = N3.frac (198675244063606162671277605982103770923415688000752669035524990072150625719391012805017910228476131227906538944898768601977) (((77 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_99e9f2bed119354e
  have hBridge7 : q11EdgeS001G009082P03AtanP6 = N3.frac (577837634276593225294818233529524843799719723078926065707282921866158029470418118808496623872254049215539578724576172480712890625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_64771ec0990032ea
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (53721791295 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 53721791295 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS001G009082P03AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((77 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt14 : (((77 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt15 : (53721791295 : Int) * (198675244063606162671277605982103770923415688000752669035524990072150625719391012805017910228476131227906538944898768601977 : Int) * (((77 * 2 ^ 440 : Nat) : Int) : Int) = (10673189997068237976102195239577822286580227019305270688840682457413022906700783224409844702031240487714627164963641151737907318390215 : Int) * 1099511627776 * ((77 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G009082P03AtanDown * q11EdgeS001G009082P03AtanH0) = N3.frac (10673189997068237976102195239577822286580227019305270688840682457413022906700783224409844702031240487714627164963641151737907318390215) (((77 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (53721791295 : Int) * (577837634276593225294818233529524843799719723078926065707282921866158029470418118808496623872254049215539578724576172480712890625 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (31042472791003679552899139986633704879126017742741260914662109690011533582698261555016569700377346773175875719053903425338780322972412109375 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS001G009082P03AtanDown * q11EdgeS001G009082P03AtanP6) = N3.frac (31042472791003679552899139986633704879126017742741260914662109690011533582698261555016569700377346773175875719053903425338780322972412109375) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (31042472791003679552899139986633704879126017742741260914662109690011533582698261555016569700377346773175875719053903425338780322972412109375 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (31042472791003679552899139986633704879126017742741260914662109690011533582698261555016569700377346773175875719053903425338780322972412109375 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS001G009082P03AtanDown * q11EdgeS001G009082P03AtanP6) / (13 : Rat)) = N3.frac (31042472791003679552899139986633704879126017742741260914662109690011533582698261555016569700377346773175875719053903425338780322972412109375) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((77 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt32 : ((10673189997068237976102195239577822286580227019305270688840682457413022906700783224409844702031240487714627164963641151737907318390215 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (31042472791003679552899139986633704879126017742741260914662109690011533582698261555016569700377346773175875719053903425338780322972412109375 : Int) * ((77 * 2 ^ 440 : Nat) : Int)) * (((1001 * 2 ^ 520 : Nat) : Int) : Int) = (167740234546408952605574263520213626982397225590867073460631111061308757609419203060207478200038282228738470579820584687121734751467991461193236947975467660045 : Int) * ((77 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS001G009082P03AtanDown * q11EdgeS001G009082P03AtanH0) - ((q11EdgeS001G009082P03AtanDown * q11EdgeS001G009082P03AtanP6) / (13 : Rat))) = N3.frac (167740234546408952605574263520213626982397225590867073460631111061308757609419203060207478200038282228738470579820584687121734751467991461193236947975467660045) (((1001 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((77 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt37 : ((10673189997068237976102195239577822286580227019305270688840682457413022906700783224409844702031240487714627164963641151737907318390215 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (31042472791003679552899139986633704879126017742741260914662109690011533582698261555016569700377346773175875719053903425338780322972412109375 : Int) * ((77 * 2 ^ 440 : Nat) : Int)) * (((1001 * 2 ^ 520 : Nat) : Int) : Int) = (167740234546408957386115073334780278128864783532457624846037843443462938467384095321983649935570561701290204437931987756206595485769118963365406685726932503795 : Int) * ((77 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS001G009082P03AtanDown * q11EdgeS001G009082P03AtanH0) + ((q11EdgeS001G009082P03AtanDown * q11EdgeS001G009082P03AtanP6) / (13 : Rat))) = N3.frac (167740234546408957386115073334780278128864783532457624846037843443462938467384095321983649935570561701290204437931987756206595485769118963365406685726932503795) (((1001 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((839402989 : Int) * 1099511627776 - (53721791295 : Int) * 17179869184) * (1099511627776 : Int) = (1 : Int) * 17179869184 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS001G009082P03AtanUp - q11EdgeS001G009082P03AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt47 : ((167740234546408957386115073334780278128864783532457624846037843443462938467384095321983649935570561701290204437931987756206595485769118963365406685726932503795 : Int) * 1099511627776 + (1 : Int) * ((1001 * 2 ^ 520 : Nat) : Int)) * (((1001 * 2 ^ 520 : Nat) : Int) : Int) = (167740234549533827684981381558393256955887743004511971586845479565472954583969092432542235321310988110456759901062974514259123515287462387020374259318528969971 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS001G009082P03AtanDown * q11EdgeS001G009082P03AtanH0) + ((q11EdgeS001G009082P03AtanDown * q11EdgeS001G009082P03AtanP6) / (13 : Rat))) + (q11EdgeS001G009082P03AtanUp - q11EdgeS001G009082P03AtanDown)) = N3.frac (167740234549533827684981381558393256955887743004511971586845479565472954583969092432542235321310988110456759901062974514259123515287462387020374259318528969971) (((1001 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS001G009082P03AtanSeries.lo = N3.frac (167740234546408952605574263520213626982397225590867073460631111061308757609419203060207478200038282228738470579820584687121734751467991461193236947975467660045) (((1001 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4d0eaf2b62efa95c
  have hBridge52 : q11EdgeS001G009082P03AtanSeries.hi = N3.frac (167740234549533827684981381558393256955887743004511971586845479565472954583969092432542235321310988110456759901062974514259123515287462387020374259318528969971) (((1001 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_61a4726e9bf48f90
  have hInt53 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt54 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt55 : (167740234546408952605574263520213626982397225590867073460631111061308757609419203060207478200038282228738470579820584687121734751467991461193236947975467660045 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) = (167740234546408952605574263520213626982397225590867073460631111061308757609419203060207478200038282228738470579820584687121734751467991461193236947975467660045 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS001G009082P03AtanDown * q11EdgeS001G009082P03AtanH0) - ((q11EdgeS001G009082P03AtanDown * q11EdgeS001G009082P03AtanP6) / (13 : Rat))) = q11EdgeS001G009082P03AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt58 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt59 : (167740234549533827684981381558393256955887743004511971586845479565472954583969092432542235321310988110456759901062974514259123515287462387020374259318528969971 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) = (167740234549533827684981381558393256955887743004511971586845479565472954583969092432542235321310988110456759901062974514259123515287462387020374259318528969971 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS001G009082P03AtanDown * q11EdgeS001G009082P03AtanH0) + ((q11EdgeS001G009082P03AtanDown * q11EdgeS001G009082P03AtanP6) / (13 : Rat))) + (q11EdgeS001G009082P03AtanUp - q11EdgeS001G009082P03AtanDown)) = q11EdgeS001G009082P03AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_fe7002f2e72bedf7 : q11EdgeS001G009082P03AtanShifted.lo = N3.frac (167740234546408952605574263520213626982397225590867073460631111061308757609419203060207478200038282228738470579820584687121734751467991461193236947975467660045) (((1001 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G009082P03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_a8c39e288f678208 : q11EdgeS001G009082P03AtanShifted.hi = N3.frac (167740234549533827684981381558393256955887743004511971586845479565472954583969092432542235321310988110456759901062974514259123515287462387020374259318528969971) (((1001 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G009082P03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G009082P03AtanShifted_exact : atanS q11EdgeS001G009082P03AtanReduced = q11EdgeS001G009082P03AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G009082P03AtanReduced q11EdgeS001G009082P03AtanRatio q11EdgeS001G009082P03AtanIndex q11EdgeS001G009082P03AtanSeries q11EdgeS001G009082P03AtanShifted
    q11EdgeS001G009082P03AtanIndex_exact q11EdgeS001G009082P03AtanRatio_exact q11EdgeS001G009082P03AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G009082P03AtanSeries.lo = N3.frac (167740234546408952605574263520213626982397225590867073460631111061308757609419203060207478200038282228738470579820584687121734751467991461193236947975467660045) (((1001 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4d0eaf2b62efa95c
  have hBridge5 : q11EdgeS001G009082P03AtanSeries.hi = N3.frac (167740234549533827684981381558393256955887743004511971586845479565472954583969092432542235321310988110456759901062974514259123515287462387020374259318528969971) (((1001 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_61a4726e9bf48f90
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt8 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt9 : ((0 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) + (167740234546408952605574263520213626982397225590867073460631111061308757609419203060207478200038282228738470579820584687121734751467991461193236947975467660045 : Int) * 1) * (((1001 * 2 ^ 520 : Nat) : Int) : Int) = (167740234546408952605574263520213626982397225590867073460631111061308757609419203060207478200038282228738470579820584687121734751467991461193236947975467660045 : Int) * 1 * ((1001 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS001G009082P03AtanSeries.lo) = N3.frac (167740234546408952605574263520213626982397225590867073460631111061308757609419203060207478200038282228738470579820584687121734751467991461193236947975467660045) (((1001 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt13 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt14 : ((0 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) + (167740234549533827684981381558393256955887743004511971586845479565472954583969092432542235321310988110456759901062974514259123515287462387020374259318528969971 : Int) * 1) * (((1001 * 2 ^ 520 : Nat) : Int) : Int) = (167740234549533827684981381558393256955887743004511971586845479565472954583969092432542235321310988110456759901062974514259123515287462387020374259318528969971 : Int) * 1 * ((1001 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS001G009082P03AtanSeries.hi) = N3.frac (167740234549533827684981381558393256955887743004511971586845479565472954583969092432542235321310988110456759901062974514259123515287462387020374259318528969971) (((1001 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS001G009082P03AtanShifted.lo = N3.frac (167740234546408952605574263520213626982397225590867073460631111061308757609419203060207478200038282228738470579820584687121734751467991461193236947975467660045) (((1001 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_fe7002f2e72bedf7
  have hBridge17 : q11EdgeS001G009082P03AtanShifted.hi = N3.frac (167740234549533827684981381558393256955887743004511971586845479565472954583969092432542235321310988110456759901062974514259123515287462387020374259318528969971) (((1001 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a8c39e288f678208
  have hInt18 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt19 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt20 : (167740234546408952605574263520213626982397225590867073460631111061308757609419203060207478200038282228738470579820584687121734751467991461193236947975467660045 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) = (167740234546408952605574263520213626982397225590867073460631111061308757609419203060207478200038282228738470579820584687121734751467991461193236947975467660045 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS001G009082P03AtanSeries.lo) = q11EdgeS001G009082P03AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt23 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt24 : (167740234549533827684981381558393256955887743004511971586845479565472954583969092432542235321310988110456759901062974514259123515287462387020374259318528969971 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) = (167740234549533827684981381558393256955887743004511971586845479565472954583969092432542235321310988110456759901062974514259123515287462387020374259318528969971 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS001G009082P03AtanSeries.hi) = q11EdgeS001G009082P03AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS001G009082P03AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_edc3a308f844120a : q11EdgeS001G009082P03AtanPositive.lo = N3.frac (498700221947337082847190842838707360078424710141948698896258345348113121656598341287809616327698127597712161168898294682187704595165474381595347947847891135858521847047906173) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G009082P03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_82d35d3011a540b0 : q11EdgeS001G009082P03AtanPositive.hi = N3.frac (498700221947635094159350025786119515304677525785578353270612815633793207674355712635136522430615354403604628173864809255377256214034936563932635382074151531963998846883732611) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G009082P03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G009082P03AtanPositive_exact : atanP q11EdgeS001G009082P03AtanMagnitude = q11EdgeS001G009082P03AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G009082P03AtanMagnitude q11EdgeS001G009082P03AtanReduced q11EdgeS001G009082P03AtanShifted q11EdgeS001G009082P03AtanPositive
    q11EdgeS001G009082P03AtanReduced_exact q11EdgeS001G009082P03AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G009082P03AtanMagnitude = N3.frac (2225351921665062865599) (108729992912500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (108729992912500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 108729992912499999999 rfl
  have hInt7 : (1 : Int) * 108729992912500000000 < (2225351921665062865599 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2116621928752562865598 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G009082P03AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS001G009082P03AtanShifted.lo = N3.frac (167740234546408952605574263520213626982397225590867073460631111061308757609419203060207478200038282228738470579820584687121734751467991461193236947975467660045) (((1001 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_fe7002f2e72bedf7
  have hBridge24 : q11EdgeS001G009082P03AtanShifted.hi = N3.frac (167740234549533827684981381558393256955887743004511971586845479565472954583969092432542235321310988110456759901062974514259123515287462387020374259318528969971) (((1001 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a8c39e288f678208
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt32 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt33 : ((157079632679489661923 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) - (167740234549533827684981381558393256955887743004511971586845479565472954583969092432542235321310988110456759901062974514259123515287462387020374259318528969971 : Int) * 100000000000000000000) * (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) = (498700221947337082847190842838707360078424710141948698896258345348113121656598341287809616327698127597712161168898294682187704595165474381595347947847891135858521847047906173 : Int) * 100000000000000000000 * ((1001 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G009082P03AtanShifted.hi) = N3.frac (498700221947337082847190842838707360078424710141948698896258345348113121656598341287809616327698127597712161168898294682187704595165474381595347947847891135858521847047906173) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt42 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt43 : ((314159265358979323847 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) - (167740234546408952605574263520213626982397225590867073460631111061308757609419203060207478200038282228738470579820584687121734751467991461193236947975467660045 : Int) * 200000000000000000000) * (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) = (498700221947635094159350025786119515304677525785578353270612815633793207674355712635136522430615354403604628173864809255377256214034936563932635382074151531963998846883732611 : Int) * 200000000000000000000 * ((1001 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G009082P03AtanShifted.lo) = N3.frac (498700221947635094159350025786119515304677525785578353270612815633793207674355712635136522430615354403604628173864809255377256214034936563932635382074151531963998846883732611) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G009082P03AtanPositive.lo = N3.frac (498700221947337082847190842838707360078424710141948698896258345348113121656598341287809616327698127597712161168898294682187704595165474381595347947847891135858521847047906173) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_edc3a308f844120a
  have hBridge46 : q11EdgeS001G009082P03AtanPositive.hi = N3.frac (498700221947635094159350025786119515304677525785578353270612815633793207674355712635136522430615354403604628173864809255377256214034936563932635382074151531963998846883732611) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_82d35d3011a540b0
  have hInt47 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt48 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt49 : (498700221947337082847190842838707360078424710141948698896258345348113121656598341287809616327698127597712161168898294682187704595165474381595347947847891135858521847047906173 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) = (498700221947337082847190842838707360078424710141948698896258345348113121656598341287809616327698127597712161168898294682187704595165474381595347947847891135858521847047906173 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G009082P03AtanShifted.hi) = q11EdgeS001G009082P03AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt52 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt53 : (498700221947635094159350025786119515304677525785578353270612815633793207674355712635136522430615354403604628173864809255377256214034936563932635382074151531963998846883732611 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) = (498700221947635094159350025786119515304677525785578353270612815633793207674355712635136522430615354403604628173864809255377256214034936563932635382074151531963998846883732611 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G009082P03AtanShifted.lo) = q11EdgeS001G009082P03AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G009082P03AtanValue_exact : atanI q11EdgeS001G009082P03AtanArgument = q11EdgeS001G009082P03AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G009082P03AtanArgument q11EdgeS001G009082P03AtanMagnitude q11EdgeS001G009082P03AtanPositive q11EdgeS001G009082P03AtanValue
    q11EdgeS001G009082P03AtanMagnitude_exact q11EdgeS001G009082P03AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G009082P03AtanArgument = N3.frac (2225351921665062865599) (108729992912500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (108729992912500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 108729992912499999999 rfl
  have hInt7 : (0 : Int) * 108729992912500000000 ≤ (2225351921665062865599 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2225351921665062865599 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G009082P03AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G009082P03AtanPositive.lo = N3.frac (498700221947337082847190842838707360078424710141948698896258345348113121656598341287809616327698127597712161168898294682187704595165474381595347947847891135858521847047906173) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_edc3a308f844120a
  have hBridge10 : q11EdgeS001G009082P03AtanPositive.hi = N3.frac (498700221947635094159350025786119515304677525785578353270612815633793207674355712635136522430615354403604628173864809255377256214034936563932635382074151531963998846883732611) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_82d35d3011a540b0
  have hInt11 : 0 < ((95462799072265625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt12 : (1673429723206 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) ≤ (498700221947337082847190842838707360078424710141948698896258345348113121656598341287809616327698127597712161168898294682187704595165474381595347947847891135858521847047906173 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1323679981097758777353509439414464326585380193319568644495727397888436264664537321702279794074577681117127771004588703827375346577678487947226800073373688901416527748661248 rfl
  have hInt13 : (498700221947337082847190842838707360078424710141948698896258345348113121656598341287809616327698127597712161168898294682187704595165474381595347947847891135858521847047906173 : Int) * 1099511627776 < ((1673429723206 : Int)+1) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 326342719869306042410966779213028210810300488615591216782781738548534556755443385622113056447748428449686629310164174404195272033665449356690958811623163911098583472251338751 rfl
  have hBridge14 : (rdn q11EdgeS001G009082P03AtanPositive.lo) = N3.frac (1673429723206) 1099511627776 := root129_rdn_cert (1673429723206 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((95462799072265625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt16 : ((1673429723208 : Int)-1) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) < (498700221947635094159350025786119515304677525785578353270612815633793207674355712635136522430615354403604628173864809255377256214034936563932635382074151531963998846883732611 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1324183058498861324353420372590686420177917435171276247553382023570454366865409998315571090859156597417285430705614254543048925678773709815144395552383167319828135344603135 rfl
  have hInt17 : (498700221947635094159350025786119515304677525785578353270612815633793207674355712635136522430615354403604628173864809255377256214034936563932635382074151531963998846883732611 : Int) * 1099511627776 ≤ (1673429723208 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 326342216791904939863966868279851988716707951373739509179724083922852538653242512945499765150963849533386471650463148853479598454564354134823041216144154432680171864655396864 rfl
  have hBridge18 : (rup q11EdgeS001G009082P03AtanPositive.hi) = N3.frac (1673429723208) 1099511627776 := root129_rup_cert (1673429723208 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G009082P03AtanValue.lo = N3.frac (836714861603) (549755813888) := rfl
  have hBridge20 : q11EdgeS001G009082P03AtanValue.hi = N3.frac (209178715401) (137438953472) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1673429723206 : Int) * 549755813888 = (836714861603 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G009082P03AtanPositive.lo) = q11EdgeS001G009082P03AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1673429723208 : Int) * 137438953472 = (209178715401 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G009082P03AtanPositive.hi) = q11EdgeS001G009082P03AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G009082P03 : EV := ⟨⟨((-10662293715 : Rat) / 17179869184), ((-682386797755 : Rat) / 1099511627776)⟩, ⟨((633892604481 : Rat) / 1099511627776), ((1267785208967 : Rat) / 2199023255552)⟩, ⟨((836714861603 : Rat) / 549755813888), ((209178715401 : Rat) / 137438953472)⟩⟩
theorem q11EdgeS001G009082P03AtU_exact : edge q11EdgeS001G009082P03U q11EdgeS001G009082Y = q11EdgeS001G009082P03 := by
  refine q11Edge082_exact q11EdgeS001G009082P03U q11EdgeS001G009082Y q11EdgeS001G009082P03LogArgument q11EdgeS001G009082P03AtanArgument q11EdgeS001G009082P03LogValue q11EdgeS001G009082P03AtanValue q11EdgeS001G009082P03
    q11EdgeS001G009082P03LogArgument_exact q11EdgeS001G009082P03AtanArgument_exact q11EdgeS001G009082P03LogValue_exact q11EdgeS001G009082P03AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G009082P03U = N3.frac (2225351921665062865599) (1251803506624015911250) := rfl
  have hBridge5 : q11EdgeS001G009082Y = N3.frac (86983994330000000) (1001442805299212729) := rfl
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
  have hInt17 : 0 < (1251803506624015911250 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1251803506624015911249 rfl
  have hInt18 : (0 : Int) * 1251803506624015911250 ≤ (2225351921665062865599 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2225351921665062865599 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G009082P03U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1001442805299212729 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1001442805299212728 rfl
  have hInt22 : (0 : Int) * 1001442805299212729 ≤ (86983994330000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 86983994330000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G009082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G009082P03LogValue.lo = N3.frac (633892604481) (549755813888) := rfl
  have hBridge25 : q11EdgeS001G009082P03LogValue.hi = N3.frac (1267785208967) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (633892604481 : Int) * (1099511627776 : Int) = (633892604481 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G009082P03LogValue.lo) = N3.frac (633892604481) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1267785208967 : Int) * (2199023255552 : Int) = (1267785208967 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G009082P03LogValue.hi) = N3.frac (1267785208967) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G009082P03AtanValue.lo = N3.frac (836714861603) (549755813888) := rfl
  have hBridge37 : q11EdgeS001G009082P03AtanValue.hi = N3.frac (209178715401) (137438953472) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((633892604481 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-465619023295 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G009082P03LogValue.lo) - (1 : Rat)) = N3.frac (-465619023295) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1251803506624015911250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (275274502244775306598522290176000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (2225351921665062865599 : Int) * (-465619023295 : Int) * (275274502244775306598522290176000 : Int) = (-207233237650667584320996047025741 : Int) * 1251803506624015911250 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS001G009082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G009082P03LogValue.lo) - (1 : Rat))) = N3.frac (-207233237650667584320996047025741) (275274502244775306598522290176000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1001442805299212729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (4301164097574614165601910784 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (86983994330000000 : Int) * (836714861603 : Int) * (4301164097574614165601910784 : Int) = (568600006074235052429609375 : Int) * 1001442805299212729 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS001G009082Y * q11EdgeS001G009082P03AtanValue.lo) = N3.frac (568600006074235052429609375) (4301164097574614165601910784) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (275274502244775306598522290176000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (4301164097574614165601910784 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (275274502244775306598522290176000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-207233237650667584320996047025741 : Int) * 4301164097574614165601910784 + (568600006074235052429609375 : Int) * 275274502244775306598522290176000) * (275274502244775306598522290176000 : Int) = (-170842837261916540965501047025741 : Int) * 275274502244775306598522290176000 * 4301164097574614165601910784 := rfl
  have hBridge57 : ((q11EdgeS001G009082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G009082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS001G009082Y * q11EdgeS001G009082P03AtanValue.lo)) = N3.frac (-170842837261916540965501047025741) (275274502244775306598522290176000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1267785208967 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-931238046585 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G009082P03LogValue.hi) - (1 : Rat)) = N3.frac (-931238046585) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (1251803506624015911250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (550549004489550613197044580352000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (2225351921665062865599 : Int) * (-931238046585 : Int) * (550549004489550613197044580352000 : Int) = (-414466475299109816720327031185883 : Int) * 1251803506624015911250 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS001G009082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G009082P03LogValue.hi) - (1 : Rat))) = N3.frac (-414466475299109816720327031185883) (550549004489550613197044580352000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1001442805299212729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (1075291024393653541400477696 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (86983994330000000 : Int) * (209178715401 : Int) * (1075291024393653541400477696 : Int) = (142150001518728653721328125 : Int) * 1001442805299212729 * 137438953472 := rfl
  have hBridge72 : (q11EdgeS001G009082Y * q11EdgeS001G009082P03AtanValue.hi) = N3.frac (142150001518728653721328125) (1075291024393653541400477696) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (550549004489550613197044580352000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1075291024393653541400477696 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (550549004489550613197044580352000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-414466475299109816720327031185883 : Int) * 1075291024393653541400477696 + (142150001518728653721328125 : Int) * 550549004489550613197044580352000) * (550549004489550613197044580352000 : Int) = (-341685674521520746015007031185883 : Int) * 550549004489550613197044580352000 * 1075291024393653541400477696 := rfl
  have hBridge77 : ((q11EdgeS001G009082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G009082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS001G009082Y * q11EdgeS001G009082P03AtanValue.hi)) = N3.frac (-341685674521520746015007031185883) (550549004489550613197044580352000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (275274502244775306598522290176000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-682386797760 : Int) * 275274502244775306598522290176000 ≤ (-170842837261916540965501047025741 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 70030350050380666477336523177984 rfl
  have hInt80 : (-170842837261916540965501047025741 : Int) * 1099511627776 < ((-682386797760 : Int)+1) * 275274502244775306598522290176000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 205244152194394640121185766998015 rfl
  have hBridge81 : (rdn ((q11EdgeS001G009082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G009082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS001G009082Y * q11EdgeS001G009082P03AtanValue.lo))) = N3.frac (-682386797760) 1099511627776 := root129_rdn_cert (-682386797760 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (550549004489550613197044580352000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-682386797755 : Int)-1) * 550549004489550613197044580352000 < (-341685674521520746015007031185883 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 480304909103198446300702328225791 rfl
  have hInt84 : (-341685674521520746015007031185883 : Int) * 1099511627776 ≤ (-682386797755 : Int) * 550549004489550613197044580352000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 70244095386352166896342252126208 rfl
  have hBridge85 : (rup ((q11EdgeS001G009082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G009082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS001G009082Y * q11EdgeS001G009082P03AtanValue.hi))) = N3.frac (-682386797755) 1099511627776 := root129_rup_cert (-682386797755 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G009082P03.g.lo = N3.frac (-10662293715) (17179869184) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-682386797760 : Int) * 17179869184 = (-10662293715 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G009082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G009082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS001G009082Y * q11EdgeS001G009082P03AtanValue.lo))) = q11EdgeS001G009082P03.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G009082P03.g.hi = N3.frac (-682386797755) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-682386797755 : Int) * 1099511627776 = (-682386797755 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G009082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G009082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS001G009082Y * q11EdgeS001G009082P03AtanValue.hi))) = q11EdgeS001G009082P03.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G009082P03.l.lo = N3.frac (633892604481) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (633892604481 : Int) * 1099511627776 = (633892604481 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G009082P03LogValue.lo) = q11EdgeS001G009082P03.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G009082P03.l.hi = N3.frac (1267785208967) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1267785208967 : Int) * 2199023255552 = (1267785208967 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G009082P03LogValue.hi) = q11EdgeS001G009082P03.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G009082P03.a.lo = N3.frac (836714861603) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (836714861603 : Int) * 549755813888 = (836714861603 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS001G009082P03AtanValue.lo = q11EdgeS001G009082P03.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G009082P03.a.hi = N3.frac (209178715401) (137438953472) := rfl
  have hInt112 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (209178715401 : Int) * 137438953472 = (209178715401 : Int) * 137438953472 := rfl
  have hBridge115 : q11EdgeS001G009082P03AtanValue.hi = q11EdgeS001G009082P03.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G009082P03_exact : edge (q11EdgeS001G009082X - pinnedEdge 3) q11EdgeS001G009082Y = q11EdgeS001G009082P03 := by
  rw [q11EdgeS001G009082P03U_exact]
  exact q11EdgeS001G009082P03AtU_exact

end Li2Lean.P0.Q11Data
end
