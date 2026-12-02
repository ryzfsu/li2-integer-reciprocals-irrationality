/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S001G011.Coordinates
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
def q11EdgeS001G011082E0U : Rat := ((12030827032068942204529 : Rat) / 5007809373708773605000)
def q11EdgeS001G011082E0LogArgument : Rat := ((144945564758891690809693585083421318468111841 : Rat) / 25078154723405459334410359353144696025000000)
def q11EdgeS001G011082E0AtanArgument : Rat := ((255975043235509408607 : Rat) / 9627881350000000000)
theorem q11EdgeS001G011082E0U_exact : q11EdgeS001G011082X = q11EdgeS001G011082E0U := by
  have hBridge1 : q11EdgeS001G011082X = N3.frac (12030827032068942204529) (5007809373708773605000) := rfl
  have hBridge2 : q11EdgeS001G011082E0U = N3.frac (12030827032068942204529) (5007809373708773605000) := rfl
  have hInt3 : (5007809373708773605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5007809373708773605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (12030827032068942204529 : Int) * 5007809373708773605000 = (12030827032068942204529 : Int) * 5007809373708773605000 := rfl
  have hBridge6 : q11EdgeS001G011082X = q11EdgeS001G011082E0U := by simpa only [hBridge1, hBridge2] using N3.eq hInt3 hInt4 hInt5
  exact hBridge6
theorem q11EdgeS001G011082E0LogArgument_exact : q11EdgeS001G011082E0U ^ 2 + q11EdgeS001G011082Y ^ 2 = q11EdgeS001G011082E0LogArgument := by
  have hBridge1 : q11EdgeS001G011082E0U = N3.frac (12030827032068942204529) (5007809373708773605000) := rfl
  have hInt2 : (5007809373708773605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5007809373708773605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25078154723405459334410359353144696025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (12030827032068942204529 : Int) * (12030827032068942204529 : Int) * (25078154723405459334410359353144696025000000 : Int) = (144740799075560792499791085083421318468111841 : Int) * 5007809373708773605000 * 5007809373708773605000 := rfl
  have hBridge6 : (q11EdgeS001G011082E0U * q11EdgeS001G011082E0U) = N3.frac (144740799075560792499791085083421318468111841) (25078154723405459334410359353144696025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G011082E0U ^ 2) = (q11EdgeS001G011082E0U * q11EdgeS001G011082E0U) := pow_two q11EdgeS001G011082E0U
  have hBridge8 : (q11EdgeS001G011082E0U ^ 2) = N3.frac (144740799075560792499791085083421318468111841) (25078154723405459334410359353144696025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G011082Y = N3.frac (90502084690000000) (1001561874741754721) := rfl
  have hInt10 : (1001561874741754721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1001561874741754721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1003126188936218373376414374125787841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (90502084690000000 : Int) * (90502084690000000 : Int) * (1003126188936218373376414374125787841 : Int) = (8190627333235932396100000000000000 : Int) * 1001561874741754721 * 1001561874741754721 := rfl
  have hBridge14 : (q11EdgeS001G011082Y * q11EdgeS001G011082Y) = N3.frac (8190627333235932396100000000000000) (1003126188936218373376414374125787841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS001G011082Y ^ 2) = (q11EdgeS001G011082Y * q11EdgeS001G011082Y) := pow_two q11EdgeS001G011082Y
  have hBridge16 : (q11EdgeS001G011082Y ^ 2) = N3.frac (8190627333235932396100000000000000) (1003126188936218373376414374125787841) := hBridge15.trans hBridge14
  have hInt17 : (25078154723405459334410359353144696025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1003126188936218373376414374125787841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (25078154723405459334410359353144696025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((144740799075560792499791085083421318468111841 : Int) * 1003126188936218373376414374125787841 + (8190627333235932396100000000000000 : Int) * 25078154723405459334410359353144696025000000) * (25078154723405459334410359353144696025000000 : Int) = (144945564758891690809693585083421318468111841 : Int) * 25078154723405459334410359353144696025000000 * 1003126188936218373376414374125787841 := rfl
  have hBridge21 : ((q11EdgeS001G011082E0U ^ 2) + (q11EdgeS001G011082Y ^ 2)) = N3.frac (144945564758891690809693585083421318468111841) (25078154723405459334410359353144696025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G011082E0LogArgument = N3.frac (144945564758891690809693585083421318468111841) (25078154723405459334410359353144696025000000) := rfl
  have hInt23 : (25078154723405459334410359353144696025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25078154723405459334410359353144696025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (144945564758891690809693585083421318468111841 : Int) * 25078154723405459334410359353144696025000000 = (144945564758891690809693585083421318468111841 : Int) * 25078154723405459334410359353144696025000000 := rfl
  have hBridge26 : ((q11EdgeS001G011082E0U ^ 2) + (q11EdgeS001G011082Y ^ 2)) = q11EdgeS001G011082E0LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G011082E0AtanArgument_exact : q11EdgeS001G011082E0U / q11EdgeS001G011082Y = q11EdgeS001G011082E0AtanArgument := by
  have hBridge1 : q11EdgeS001G011082E0U = N3.frac (12030827032068942204529) (5007809373708773605000) := rfl
  have hBridge2 : q11EdgeS001G011082Y = N3.frac (90502084690000000) (1001561874741754721) := rfl
  have hInt3 : (5007809373708773605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1001561874741754721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (9627881350000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (90502084690000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (12030827032068942204529 : Int) * 1001561874741754721 * (9627881350000000000 : Int) = (255975043235509408607 : Int) * 5007809373708773605000 * (90502084690000000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G011082E0U / q11EdgeS001G011082Y) = N3.frac (255975043235509408607) (9627881350000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G011082E0AtanArgument = N3.frac (255975043235509408607) (9627881350000000000) := rfl
  have hInt10 : (9627881350000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (9627881350000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (255975043235509408607 : Int) * 9627881350000000000 = (255975043235509408607 : Int) * 9627881350000000000 := rfl
  have hBridge13 : (q11EdgeS001G011082E0U / q11EdgeS001G011082Y) = q11EdgeS001G011082E0AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G011082E0LogK : Int := 3
def q11EdgeS001G011082E0LogDown : Rat := ((794363339351 : Rat) / 1099511627776)
def q11EdgeS001G011082E0LogUp : Rat := ((99295417419 : Rat) / 137438953472)
def q11EdgeS001G011082E0LogY : Rat := ((-305148288425 : Rat) / 1893874967127)
theorem q11EdgeS001G011082E0LogK_exact : logRed q11EdgeS001G011082E0LogArgument = q11EdgeS001G011082E0LogK := by
  have hBridge1 : q11EdgeS001G011082E0LogArgument = N3.frac (144945564758891690809693585083421318468111841) (25078154723405459334410359353144696025000000) := rfl
  have hInt2 : (25078154723405459334410359353144696025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (8784638271237516032944027198798747083529761 : Int) * 144945564758891690809693585083421318468111841 + (-50773048075930770860897392707842106296297888 : Int) * 25078154723405459334410359353144696025000000 = 1 := rfl
  have hBridge4 : q11EdgeS001G011082E0LogArgument.num = (144945564758891690809693585083421318468111841 : Int) ∧ q11EdgeS001G011082E0LogArgument.den = (25078154723405459334410359353144696025000000 : Nat) := N3.canonical hInt2 (8784638271237516032944027198798747083529761) (-50773048075930770860897392707842106296297888) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 146 ≤ 144945564758891690809693585083421318468111841 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (144945564758891690809693585083421318468111841 : Nat) < 2 ^ (146 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 144945564758891690809693585083421318468111841 = 146 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 25078154723405459334410359353144696025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (25078154723405459334410359353144696025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 25078154723405459334410359353144696025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (25078154723405459334410359353144696025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (100312618893621837337641437412578784100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (144945564758891690809693585083421318468111841 : Int) * 1 * (100312618893621837337641437412578784100000000 : Int) = (144945564758891690809693585083421318468111841 : Int) * 25078154723405459334410359353144696025000000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS001G011082E0LogArgument / pow2z (2 : Int)) = N3.frac (144945564758891690809693585083421318468111841) (100312618893621837337641437412578784100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (100312618893621837337641437412578784100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 100312618893621837337641437412578784099999999 rfl
  have hInt41 : (4 : Int) * 100312618893621837337641437412578784100000000 < (144945564758891690809693585083421318468111841 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 33586218702187723078515005599948819004335522 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS001G011082E0LogArgument / pow2z (2 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (146 : Int) - 144 = 2 := rfl
  have he : (Nat.log2 q11EdgeS001G011082E0LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G011082E0LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 144945564758891690809693585083421318468111841 : Int) - (Nat.log2 25078154723405459334410359353144696025000000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS001G011082E0LogArgument (2) he hBridge42
theorem q11EdgeS001G011082E0LogDown_exact : rdn (q11EdgeS001G011082E0LogArgument / pow2z q11EdgeS001G011082E0LogK) = q11EdgeS001G011082E0LogDown := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G011082E0LogK = pow2z (3 : Int) := by simp only [q11EdgeS001G011082E0LogK]
  have hBridge8 : pow2z q11EdgeS001G011082E0LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G011082E0LogArgument = N3.frac (144945564758891690809693585083421318468111841) (25078154723405459334410359353144696025000000) := rfl
  have hInt10 : (25078154723405459334410359353144696025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (200625237787243674675282874825157568200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (144945564758891690809693585083421318468111841 : Int) * 1 * (200625237787243674675282874825157568200000000 : Int) = (144945564758891690809693585083421318468111841 : Int) * 25078154723405459334410359353144696025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS001G011082E0LogArgument / pow2z q11EdgeS001G011082E0LogK) = N3.frac (144945564758891690809693585083421318468111841) (200625237787243674675282874825157568200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (200625237787243674675282874825157568200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (794363339351 : Int) * 200625237787243674675282874825157568200000000 ≤ (144945564758891690809693585083421318468111841 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 197308446837118148202230479991214808930095616 rfl
  have hInt18 : (144945564758891690809693585083421318468111841 : Int) * 1099511627776 < ((794363339351 : Int)+1) * 200625237787243674675282874825157568200000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3316790950125526473052394833942759269904383 rfl
  have hBridge19 : (rdn (q11EdgeS001G011082E0LogArgument / pow2z q11EdgeS001G011082E0LogK)) = N3.frac (794363339351) 1099511627776 := root129_rdn_cert (794363339351 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G011082E0LogDown = N3.frac (794363339351) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (794363339351 : Int) * 1099511627776 = (794363339351 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS001G011082E0LogArgument / pow2z q11EdgeS001G011082E0LogK)) = q11EdgeS001G011082E0LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G011082E0LogUp_exact : rup (q11EdgeS001G011082E0LogArgument / pow2z q11EdgeS001G011082E0LogK) = q11EdgeS001G011082E0LogUp := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G011082E0LogK = pow2z (3 : Int) := by simp only [q11EdgeS001G011082E0LogK]
  have hBridge8 : pow2z q11EdgeS001G011082E0LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G011082E0LogArgument = N3.frac (144945564758891690809693585083421318468111841) (25078154723405459334410359353144696025000000) := rfl
  have hInt10 : (25078154723405459334410359353144696025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (200625237787243674675282874825157568200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (144945564758891690809693585083421318468111841 : Int) * 1 * (200625237787243674675282874825157568200000000 : Int) = (144945564758891690809693585083421318468111841 : Int) * 25078154723405459334410359353144696025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS001G011082E0LogArgument / pow2z q11EdgeS001G011082E0LogK) = N3.frac (144945564758891690809693585083421318468111841) (200625237787243674675282874825157568200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (200625237787243674675282874825157568200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((794363339352 : Int)-1) * 200625237787243674675282874825157568200000000 < (144945564758891690809693585083421318468111841 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 197308446837118148202230479991214808930095615 rfl
  have hInt18 : (144945564758891690809693585083421318468111841 : Int) * 1099511627776 ≤ (794363339352 : Int) * 200625237787243674675282874825157568200000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3316790950125526473052394833942759269904384 rfl
  have hBridge19 : (rup (q11EdgeS001G011082E0LogArgument / pow2z q11EdgeS001G011082E0LogK)) = N3.frac (794363339352) 1099511627776 := root129_rup_cert (794363339352 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G011082E0LogUp = N3.frac (99295417419) (137438953472) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (794363339352 : Int) * 137438953472 = (99295417419 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS001G011082E0LogArgument / pow2z q11EdgeS001G011082E0LogK)) = q11EdgeS001G011082E0LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G011082E0LogY_exact : logCoordinate q11EdgeS001G011082E0LogDown = q11EdgeS001G011082E0LogY := by
  have hBridge1 : q11EdgeS001G011082E0LogDown = N3.frac (794363339351) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((794363339351 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-305148288425 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS001G011082E0LogDown - (1 : Rat)) = N3.frac (-305148288425) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((794363339351 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1893874967127 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS001G011082E0LogDown + (1 : Rat)) = N3.frac (1893874967127) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1893874967127 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1893874967127 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-305148288425 : Int) * 1099511627776 * (1893874967127 : Int) = (-305148288425 : Int) * 1099511627776 * (1893874967127 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G011082E0LogDown - (1 : Rat)) / (q11EdgeS001G011082E0LogDown + (1 : Rat))) = N3.frac (-305148288425) (1893874967127) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G011082E0LogDown = ((q11EdgeS001G011082E0LogDown - (1 : Rat)) / (q11EdgeS001G011082E0LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G011082E0LogDown = N3.frac (-305148288425) (1893874967127) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G011082E0LogY = N3.frac (-305148288425) (1893874967127) := rfl
  have hInt23 : (1893874967127 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1893874967127 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-305148288425 : Int) * 1893874967127 = (-305148288425 : Int) * 1893874967127 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G011082E0LogDown = q11EdgeS001G011082E0LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G011082E0LogH0 : Rat := ((46111043148701381665788707451913230099489135256160401852752980259467187177761013921918505020234404808352942922993414580736348 : Rat) / 45709214888636614959361014678144262987743990389597929178807662072063433595174004798867482206889472447018883675816179428266973)
def q11EdgeS001G011082E0LogH1 : Rat := ((4315375585275122848872170822391822216460107779658813268247778593960264261158424025301973214199627279 : Rat) / 12743864773960441078060924219512152526765525927823572379575982005325532384934172672937008633289469837)
def q11EdgeS001G011082E0LogH2 : Rat := ((3620271415739416571840888116459465459014166379529994623797322389372090680928 : Rat) / 17765136611147987743584429648508461865109411994315232408658593806902901545265)
def q11EdgeS001G011082E0LogH3 : Rat := ((144431613316325017678664612820852888959327782742551 : Rat) / 990594562671809723986432937666231877297868988325357)
def q11EdgeS001G011082E0LogH4 : Rat := ((4476936178174623504200116 : Rat) / 39454386302213248636975419)
def q11EdgeS001G011082E0LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G011082E0LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G011082E0LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G011082E0LogP1 : Rat := ((93115477928706988980625 : Rat) / 3586762391110295330634129)
def q11EdgeS001G011082E0LogP2 : Rat := ((8670492229891518406825952647708725176625390625 : Rat) / 12864864450283243168654973216444569835037259588641)
def q11EdgeS001G011082E0LogP3 : Rat := ((807357027863489126508335706058070263261277573621106282995461181640625 : Rat) / 46143211977007760372946570515606394454829641543675928334178165732215328689)
def q11EdgeS001G011082E0LogP4 : Rat := ((75177435508609195278584571044670437411369925936075233149015546704238159887934863433837890625 : Rat) / 165504737324161572442349665188469513334617219841864576358129636432799121882261982765415696536226881)
def q11EdgeS001G011082E0LogP5 : Rat := ((7000182836838692595437116729572866085588246238628145398956938652064673231187040144601623226157753262424468994140625 : Rat) / 593626167384891103368324865949925493347324550514258820503995611325499137599662399985291976712850291519725762023586745821649)
def q11EdgeS001G011082E0LogP6 : Rat := ((651825370440566757794807084320107579543221955914717762107878778292821001883023142703593026338807280354737228205463471965849399566650390625 : Rat) / 2129196011555072425596788419016996361915309672939639515710668540137309359902479008374541830149605323794507951904724391782172172463038937140306458721)
theorem q11EdgeS001G011082E0LogH6_exact : hsum (q11EdgeS001G011082E0LogY ^ 2) 6 0 = q11EdgeS001G011082E0LogH6 := by
  have hBridge1 : q11EdgeS001G011082E0LogY = N3.frac (-305148288425) (1893874967127) := rfl
  have hInt2 : (1893874967127 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1893874967127 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3586762391110295330634129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-305148288425 : Int) * (-305148288425 : Int) * (3586762391110295330634129 : Int) = (93115477928706988980625 : Int) * 1893874967127 * 1893874967127 := rfl
  have hBridge6 : (q11EdgeS001G011082E0LogY * q11EdgeS001G011082E0LogY) = N3.frac (93115477928706988980625) (3586762391110295330634129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G011082E0LogY ^ 2) = (q11EdgeS001G011082E0LogY * q11EdgeS001G011082E0LogY) := pow_two q11EdgeS001G011082E0LogY
  have hBridge8 : (q11EdgeS001G011082E0LogY ^ 2) = N3.frac (93115477928706988980625) (3586762391110295330634129) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G011082E0LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G011082E0LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G011082E0LogH5_exact : hsum (q11EdgeS001G011082E0LogY ^ 2) 5 1 = q11EdgeS001G011082E0LogH5 := by
  have hBridge1 : q11EdgeS001G011082E0LogY = N3.frac (-305148288425) (1893874967127) := rfl
  have hInt2 : (1893874967127 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1893874967127 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3586762391110295330634129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-305148288425 : Int) * (-305148288425 : Int) * (3586762391110295330634129 : Int) = (93115477928706988980625 : Int) * 1893874967127 * 1893874967127 := rfl
  have hBridge6 : (q11EdgeS001G011082E0LogY * q11EdgeS001G011082E0LogY) = N3.frac (93115477928706988980625) (3586762391110295330634129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G011082E0LogY ^ 2) = (q11EdgeS001G011082E0LogY * q11EdgeS001G011082E0LogY) := pow_two q11EdgeS001G011082E0LogY
  have hBridge8 : (q11EdgeS001G011082E0LogY ^ 2) = N3.frac (93115477928706988980625) (3586762391110295330634129) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G011082E0LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G011082E0LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3586762391110295330634129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (93115477928706988980625 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3586762391110295330634129 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G011082E0LogY ^ 2) * q11EdgeS001G011082E0LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G011082E0LogY ^ 2) * q11EdgeS001G011082E0LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G011082E0LogY ^ 2) * q11EdgeS001G011082E0LogH6)) = q11EdgeS001G011082E0LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G011082E0LogY ^ 2) 5 0 q11EdgeS001G011082E0LogH6 q11EdgeS001G011082E0LogH5 q11EdgeS001G011082E0LogH6_exact hBridge32
theorem q11EdgeS001G011082E0LogH4_exact : hsum (q11EdgeS001G011082E0LogY ^ 2) 4 2 = q11EdgeS001G011082E0LogH4 := by
  have hBridge1 : q11EdgeS001G011082E0LogY = N3.frac (-305148288425) (1893874967127) := rfl
  have hInt2 : (1893874967127 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1893874967127 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3586762391110295330634129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-305148288425 : Int) * (-305148288425 : Int) * (3586762391110295330634129 : Int) = (93115477928706988980625 : Int) * 1893874967127 * 1893874967127 := rfl
  have hBridge6 : (q11EdgeS001G011082E0LogY * q11EdgeS001G011082E0LogY) = N3.frac (93115477928706988980625) (3586762391110295330634129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G011082E0LogY ^ 2) = (q11EdgeS001G011082E0LogY * q11EdgeS001G011082E0LogY) := pow_two q11EdgeS001G011082E0LogY
  have hBridge8 : (q11EdgeS001G011082E0LogY ^ 2) = N3.frac (93115477928706988980625) (3586762391110295330634129) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G011082E0LogH4 = N3.frac (4476936178174623504200116) (39454386302213248636975419) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G011082E0LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3586762391110295330634129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (39454386302213248636975419 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (93115477928706988980625 : Int) * (1 : Int) * (39454386302213248636975419 : Int) = (93115477928706988980625 : Int) * 3586762391110295330634129 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G011082E0LogY ^ 2) * q11EdgeS001G011082E0LogH5) = N3.frac (93115477928706988980625) (39454386302213248636975419) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (39454386302213248636975419 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (39454386302213248636975419 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 39454386302213248636975419 + (93115477928706988980625 : Int) * 9) * (39454386302213248636975419 : Int) = (4476936178174623504200116 : Int) * 9 * 39454386302213248636975419 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G011082E0LogY ^ 2) * q11EdgeS001G011082E0LogH5)) = N3.frac (4476936178174623504200116) (39454386302213248636975419) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (39454386302213248636975419 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (39454386302213248636975419 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (4476936178174623504200116 : Int) * 39454386302213248636975419 = (4476936178174623504200116 : Int) * 39454386302213248636975419 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G011082E0LogY ^ 2) * q11EdgeS001G011082E0LogH5)) = q11EdgeS001G011082E0LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G011082E0LogY ^ 2) 4 1 q11EdgeS001G011082E0LogH5 q11EdgeS001G011082E0LogH4 q11EdgeS001G011082E0LogH5_exact hBridge32
theorem q11EdgeS001G011082E0LogH3_exact : hsum (q11EdgeS001G011082E0LogY ^ 2) 3 3 = q11EdgeS001G011082E0LogH3 := by
  have hBridge1 : q11EdgeS001G011082E0LogY = N3.frac (-305148288425) (1893874967127) := rfl
  have hInt2 : (1893874967127 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1893874967127 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3586762391110295330634129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-305148288425 : Int) * (-305148288425 : Int) * (3586762391110295330634129 : Int) = (93115477928706988980625 : Int) * 1893874967127 * 1893874967127 := rfl
  have hBridge6 : (q11EdgeS001G011082E0LogY * q11EdgeS001G011082E0LogY) = N3.frac (93115477928706988980625) (3586762391110295330634129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G011082E0LogY ^ 2) = (q11EdgeS001G011082E0LogY * q11EdgeS001G011082E0LogY) := pow_two q11EdgeS001G011082E0LogY
  have hBridge8 : (q11EdgeS001G011082E0LogY ^ 2) = N3.frac (93115477928706988980625) (3586762391110295330634129) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G011082E0LogH3 = N3.frac (144431613316325017678664612820852888959327782742551) (990594562671809723986432937666231877297868988325357) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G011082E0LogH4 = N3.frac (4476936178174623504200116) (39454386302213248636975419) := rfl
  have hInt19 : (3586762391110295330634129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (39454386302213248636975419 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (141513508953115674855204705380890268185409855475051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (93115477928706988980625 : Int) * (4476936178174623504200116 : Int) * (141513508953115674855204705380890268185409855475051 : Int) = (416872051887048974779986777137517253416846752500 : Int) * 3586762391110295330634129 * 39454386302213248636975419 := rfl
  have hBridge23 : ((q11EdgeS001G011082E0LogY ^ 2) * q11EdgeS001G011082E0LogH4) = N3.frac (416872051887048974779986777137517253416846752500) (141513508953115674855204705380890268185409855475051) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (141513508953115674855204705380890268185409855475051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (990594562671809723986432937666231877297868988325357 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 141513508953115674855204705380890268185409855475051 + (416872051887048974779986777137517253416846752500 : Int) * 7) * (990594562671809723986432937666231877297868988325357 : Int) = (144431613316325017678664612820852888959327782742551 : Int) * 7 * 141513508953115674855204705380890268185409855475051 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G011082E0LogY ^ 2) * q11EdgeS001G011082E0LogH4)) = N3.frac (144431613316325017678664612820852888959327782742551) (990594562671809723986432937666231877297868988325357) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (990594562671809723986432937666231877297868988325357 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (990594562671809723986432937666231877297868988325357 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (144431613316325017678664612820852888959327782742551 : Int) * 990594562671809723986432937666231877297868988325357 = (144431613316325017678664612820852888959327782742551 : Int) * 990594562671809723986432937666231877297868988325357 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G011082E0LogY ^ 2) * q11EdgeS001G011082E0LogH4)) = q11EdgeS001G011082E0LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G011082E0LogY ^ 2) 3 2 q11EdgeS001G011082E0LogH4 q11EdgeS001G011082E0LogH3 q11EdgeS001G011082E0LogH4_exact hBridge32
theorem q11EdgeS001G011082E0LogH2_exact : hsum (q11EdgeS001G011082E0LogY ^ 2) 2 4 = q11EdgeS001G011082E0LogH2 := by
  have hBridge1 : q11EdgeS001G011082E0LogY = N3.frac (-305148288425) (1893874967127) := rfl
  have hInt2 : (1893874967127 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1893874967127 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3586762391110295330634129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-305148288425 : Int) * (-305148288425 : Int) * (3586762391110295330634129 : Int) = (93115477928706988980625 : Int) * 1893874967127 * 1893874967127 := rfl
  have hBridge6 : (q11EdgeS001G011082E0LogY * q11EdgeS001G011082E0LogY) = N3.frac (93115477928706988980625) (3586762391110295330634129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G011082E0LogY ^ 2) = (q11EdgeS001G011082E0LogY * q11EdgeS001G011082E0LogY) := pow_two q11EdgeS001G011082E0LogY
  have hBridge8 : (q11EdgeS001G011082E0LogY ^ 2) = N3.frac (93115477928706988980625) (3586762391110295330634129) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G011082E0LogH2 = N3.frac (3620271415739416571840888116459465459014166379529994623797322389372090680928) (17765136611147987743584429648508461865109411994315232408658593806902901545265) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G011082E0LogH3 = N3.frac (144431613316325017678664612820852888959327782742551) (990594562671809723986432937666231877297868988325357) := rfl
  have hInt19 : (3586762391110295330634129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (990594562671809723986432937666231877297868988325357 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3553027322229597548716885929701692373021882398863046481731718761380580309053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (93115477928706988980625 : Int) * (144431613316325017678664612820852888959327782742551 : Int) * (3553027322229597548716885929701692373021882398863046481731718761380580309053 : Int) = (13448818701963804624800437351554617198456796133389628413120725598302074375 : Int) * 3586762391110295330634129 * 990594562671809723986432937666231877297868988325357 := rfl
  have hBridge23 : ((q11EdgeS001G011082E0LogY ^ 2) * q11EdgeS001G011082E0LogH3) = N3.frac (13448818701963804624800437351554617198456796133389628413120725598302074375) (3553027322229597548716885929701692373021882398863046481731718761380580309053) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3553027322229597548716885929701692373021882398863046481731718761380580309053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (17765136611147987743584429648508461865109411994315232408658593806902901545265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3553027322229597548716885929701692373021882398863046481731718761380580309053 + (13448818701963804624800437351554617198456796133389628413120725598302074375 : Int) * 5) * (17765136611147987743584429648508461865109411994315232408658593806902901545265 : Int) = (3620271415739416571840888116459465459014166379529994623797322389372090680928 : Int) * 5 * 3553027322229597548716885929701692373021882398863046481731718761380580309053 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G011082E0LogY ^ 2) * q11EdgeS001G011082E0LogH3)) = N3.frac (3620271415739416571840888116459465459014166379529994623797322389372090680928) (17765136611147987743584429648508461865109411994315232408658593806902901545265) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (17765136611147987743584429648508461865109411994315232408658593806902901545265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (17765136611147987743584429648508461865109411994315232408658593806902901545265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3620271415739416571840888116459465459014166379529994623797322389372090680928 : Int) * 17765136611147987743584429648508461865109411994315232408658593806902901545265 = (3620271415739416571840888116459465459014166379529994623797322389372090680928 : Int) * 17765136611147987743584429648508461865109411994315232408658593806902901545265 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G011082E0LogY ^ 2) * q11EdgeS001G011082E0LogH3)) = q11EdgeS001G011082E0LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G011082E0LogY ^ 2) 2 3 q11EdgeS001G011082E0LogH3 q11EdgeS001G011082E0LogH2 q11EdgeS001G011082E0LogH3_exact hBridge32
theorem q11EdgeS001G011082E0LogH1_exact : hsum (q11EdgeS001G011082E0LogY ^ 2) 1 5 = q11EdgeS001G011082E0LogH1 := by
  have hBridge1 : q11EdgeS001G011082E0LogY = N3.frac (-305148288425) (1893874967127) := rfl
  have hInt2 : (1893874967127 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1893874967127 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3586762391110295330634129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-305148288425 : Int) * (-305148288425 : Int) * (3586762391110295330634129 : Int) = (93115477928706988980625 : Int) * 1893874967127 * 1893874967127 := rfl
  have hBridge6 : (q11EdgeS001G011082E0LogY * q11EdgeS001G011082E0LogY) = N3.frac (93115477928706988980625) (3586762391110295330634129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G011082E0LogY ^ 2) = (q11EdgeS001G011082E0LogY * q11EdgeS001G011082E0LogY) := pow_two q11EdgeS001G011082E0LogY
  have hBridge8 : (q11EdgeS001G011082E0LogY ^ 2) = N3.frac (93115477928706988980625) (3586762391110295330634129) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G011082E0LogH1 = N3.frac (4315375585275122848872170822391822216460107779658813268247778593960264261158424025301973214199627279) (12743864773960441078060924219512152526765525927823572379575982005325532384934172672937008633289469837) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G011082E0LogH2 = N3.frac (3620271415739416571840888116459465459014166379529994623797322389372090680928) (17765136611147987743584429648508461865109411994315232408658593806902901545265) := rfl
  have hInt19 : (3586762391110295330634129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (17765136611147987743584429648508461865109411994315232408658593806902901545265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (12743864773960441078060924219512152526765525927823572379575982005325532384934172672937008633289469837 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (93115477928706988980625 : Int) * (3620271415739416571840888116459465459014166379529994623797322389372090680928 : Int) * (12743864773960441078060924219512152526765525927823572379575982005325532384934172672937008633289469837 : Int) = (67420660621642489518529415887771374204932470384289141722451258851753466180366467656303669769804000 : Int) * 3586762391110295330634129 * 17765136611147987743584429648508461865109411994315232408658593806902901545265 := rfl
  have hBridge23 : ((q11EdgeS001G011082E0LogY ^ 2) * q11EdgeS001G011082E0LogH2) = N3.frac (67420660621642489518529415887771374204932470384289141722451258851753466180366467656303669769804000) (12743864773960441078060924219512152526765525927823572379575982005325532384934172672937008633289469837) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (12743864773960441078060924219512152526765525927823572379575982005325532384934172672937008633289469837 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (12743864773960441078060924219512152526765525927823572379575982005325532384934172672937008633289469837 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 12743864773960441078060924219512152526765525927823572379575982005325532384934172672937008633289469837 + (67420660621642489518529415887771374204932470384289141722451258851753466180366467656303669769804000 : Int) * 3) * (12743864773960441078060924219512152526765525927823572379575982005325532384934172672937008633289469837 : Int) = (4315375585275122848872170822391822216460107779658813268247778593960264261158424025301973214199627279 : Int) * 3 * 12743864773960441078060924219512152526765525927823572379575982005325532384934172672937008633289469837 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G011082E0LogY ^ 2) * q11EdgeS001G011082E0LogH2)) = N3.frac (4315375585275122848872170822391822216460107779658813268247778593960264261158424025301973214199627279) (12743864773960441078060924219512152526765525927823572379575982005325532384934172672937008633289469837) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (12743864773960441078060924219512152526765525927823572379575982005325532384934172672937008633289469837 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (12743864773960441078060924219512152526765525927823572379575982005325532384934172672937008633289469837 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (4315375585275122848872170822391822216460107779658813268247778593960264261158424025301973214199627279 : Int) * 12743864773960441078060924219512152526765525927823572379575982005325532384934172672937008633289469837 = (4315375585275122848872170822391822216460107779658813268247778593960264261158424025301973214199627279 : Int) * 12743864773960441078060924219512152526765525927823572379575982005325532384934172672937008633289469837 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G011082E0LogY ^ 2) * q11EdgeS001G011082E0LogH2)) = q11EdgeS001G011082E0LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G011082E0LogY ^ 2) 1 4 q11EdgeS001G011082E0LogH2 q11EdgeS001G011082E0LogH1 q11EdgeS001G011082E0LogH2_exact hBridge32
theorem q11EdgeS001G011082E0LogH0_exact : hsum (q11EdgeS001G011082E0LogY ^ 2) 0 6 = q11EdgeS001G011082E0LogH0 := by
  have hBridge1 : q11EdgeS001G011082E0LogY = N3.frac (-305148288425) (1893874967127) := rfl
  have hInt2 : (1893874967127 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1893874967127 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3586762391110295330634129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-305148288425 : Int) * (-305148288425 : Int) * (3586762391110295330634129 : Int) = (93115477928706988980625 : Int) * 1893874967127 * 1893874967127 := rfl
  have hBridge6 : (q11EdgeS001G011082E0LogY * q11EdgeS001G011082E0LogY) = N3.frac (93115477928706988980625) (3586762391110295330634129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G011082E0LogY ^ 2) = (q11EdgeS001G011082E0LogY * q11EdgeS001G011082E0LogY) := pow_two q11EdgeS001G011082E0LogY
  have hBridge8 : (q11EdgeS001G011082E0LogY ^ 2) = N3.frac (93115477928706988980625) (3586762391110295330634129) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G011082E0LogH0 = N3.frac (46111043148701381665788707451913230099489135256160401852752980259467187177761013921918505020234404808352942922993414580736348) (45709214888636614959361014678144262987743990389597929178807662072063433595174004798867482206889472447018883675816179428266973) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G011082E0LogH1 = N3.frac (4315375585275122848872170822391822216460107779658813268247778593960264261158424025301973214199627279) (12743864773960441078060924219512152526765525927823572379575982005325532384934172672937008633289469837) := rfl
  have hInt19 : (3586762391110295330634129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (12743864773960441078060924219512152526765525927823572379575982005325532384934172672937008633289469837 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (45709214888636614959361014678144262987743990389597929178807662072063433595174004798867482206889472447018883675816179428266973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (93115477928706988980625 : Int) * (4315375585275122848872170822391822216460107779658813268247778593960264261158424025301973214199627279 : Int) * (45709214888636614959361014678144262987743990389597929178807662072063433595174004798867482206889472447018883675816179428266973 : Int) = (401828260064766706427692773768967111745144866562472673945318187403753582587009123051022813344932361334059247177235152469375 : Int) * 3586762391110295330634129 * 12743864773960441078060924219512152526765525927823572379575982005325532384934172672937008633289469837 := rfl
  have hBridge23 : ((q11EdgeS001G011082E0LogY ^ 2) * q11EdgeS001G011082E0LogH1) = N3.frac (401828260064766706427692773768967111745144866562472673945318187403753582587009123051022813344932361334059247177235152469375) (45709214888636614959361014678144262987743990389597929178807662072063433595174004798867482206889472447018883675816179428266973) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (45709214888636614959361014678144262987743990389597929178807662072063433595174004798867482206889472447018883675816179428266973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (45709214888636614959361014678144262987743990389597929178807662072063433595174004798867482206889472447018883675816179428266973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 45709214888636614959361014678144262987743990389597929178807662072063433595174004798867482206889472447018883675816179428266973 + (401828260064766706427692773768967111745144866562472673945318187403753582587009123051022813344932361334059247177235152469375 : Int) * 1) * (45709214888636614959361014678144262987743990389597929178807662072063433595174004798867482206889472447018883675816179428266973 : Int) = (46111043148701381665788707451913230099489135256160401852752980259467187177761013921918505020234404808352942922993414580736348 : Int) * 1 * 45709214888636614959361014678144262987743990389597929178807662072063433595174004798867482206889472447018883675816179428266973 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G011082E0LogY ^ 2) * q11EdgeS001G011082E0LogH1)) = N3.frac (46111043148701381665788707451913230099489135256160401852752980259467187177761013921918505020234404808352942922993414580736348) (45709214888636614959361014678144262987743990389597929178807662072063433595174004798867482206889472447018883675816179428266973) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (45709214888636614959361014678144262987743990389597929178807662072063433595174004798867482206889472447018883675816179428266973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (45709214888636614959361014678144262987743990389597929178807662072063433595174004798867482206889472447018883675816179428266973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (46111043148701381665788707451913230099489135256160401852752980259467187177761013921918505020234404808352942922993414580736348 : Int) * 45709214888636614959361014678144262987743990389597929178807662072063433595174004798867482206889472447018883675816179428266973 = (46111043148701381665788707451913230099489135256160401852752980259467187177761013921918505020234404808352942922993414580736348 : Int) * 45709214888636614959361014678144262987743990389597929178807662072063433595174004798867482206889472447018883675816179428266973 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G011082E0LogY ^ 2) * q11EdgeS001G011082E0LogH1)) = q11EdgeS001G011082E0LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G011082E0LogY ^ 2) 0 5 q11EdgeS001G011082E0LogH1 q11EdgeS001G011082E0LogH0 q11EdgeS001G011082E0LogH1_exact hBridge32
theorem q11EdgeS001G011082E0LogP0_exact : (q11EdgeS001G011082E0LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G011082E0LogP0 := by
  have hBridge1 : q11EdgeS001G011082E0LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G011082E0LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G011082E0LogP1_exact : (q11EdgeS001G011082E0LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G011082E0LogP1 := by
  have hBridge1 : q11EdgeS001G011082E0LogP1 = N3.frac (93115477928706988980625) (3586762391110295330634129) := rfl
  have hBridge2 : q11EdgeS001G011082E0LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G011082E0LogY = N3.frac (-305148288425) (1893874967127) := rfl
  have hInt4 : (1893874967127 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1893874967127 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3586762391110295330634129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-305148288425 : Int) * (-305148288425 : Int) * (3586762391110295330634129 : Int) = (93115477928706988980625 : Int) * 1893874967127 * 1893874967127 := rfl
  have hBridge8 : (q11EdgeS001G011082E0LogY * q11EdgeS001G011082E0LogY) = N3.frac (93115477928706988980625) (3586762391110295330634129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G011082E0LogY ^ 2) = (q11EdgeS001G011082E0LogY * q11EdgeS001G011082E0LogY) := pow_two q11EdgeS001G011082E0LogY
  have hBridge10 : (q11EdgeS001G011082E0LogY ^ 2) = N3.frac (93115477928706988980625) (3586762391110295330634129) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3586762391110295330634129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3586762391110295330634129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (93115477928706988980625 : Int) * (3586762391110295330634129 : Int) = (93115477928706988980625 : Int) * 1 * 3586762391110295330634129 := rfl
  have hBridge15 : (q11EdgeS001G011082E0LogP0 * (q11EdgeS001G011082E0LogY ^ 2)) = N3.frac (93115477928706988980625) (3586762391110295330634129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3586762391110295330634129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3586762391110295330634129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (93115477928706988980625 : Int) * 3586762391110295330634129 = (93115477928706988980625 : Int) * 3586762391110295330634129 := rfl
  have hBridge19 : (q11EdgeS001G011082E0LogP0 * (q11EdgeS001G011082E0LogY ^ 2)) = q11EdgeS001G011082E0LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G011082E0LogY ^ 2) 0 q11EdgeS001G011082E0LogP0 q11EdgeS001G011082E0LogP1 q11EdgeS001G011082E0LogP0_exact hBridge19
theorem q11EdgeS001G011082E0LogP2_exact : (q11EdgeS001G011082E0LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G011082E0LogP2 := by
  have hBridge1 : q11EdgeS001G011082E0LogP2 = N3.frac (8670492229891518406825952647708725176625390625) (12864864450283243168654973216444569835037259588641) := rfl
  have hBridge2 : q11EdgeS001G011082E0LogP1 = N3.frac (93115477928706988980625) (3586762391110295330634129) := rfl
  have hBridge3 : q11EdgeS001G011082E0LogY = N3.frac (-305148288425) (1893874967127) := rfl
  have hInt4 : (1893874967127 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1893874967127 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3586762391110295330634129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-305148288425 : Int) * (-305148288425 : Int) * (3586762391110295330634129 : Int) = (93115477928706988980625 : Int) * 1893874967127 * 1893874967127 := rfl
  have hBridge8 : (q11EdgeS001G011082E0LogY * q11EdgeS001G011082E0LogY) = N3.frac (93115477928706988980625) (3586762391110295330634129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G011082E0LogY ^ 2) = (q11EdgeS001G011082E0LogY * q11EdgeS001G011082E0LogY) := pow_two q11EdgeS001G011082E0LogY
  have hBridge10 : (q11EdgeS001G011082E0LogY ^ 2) = N3.frac (93115477928706988980625) (3586762391110295330634129) := hBridge9.trans hBridge8
  have hInt11 : (3586762391110295330634129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3586762391110295330634129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (12864864450283243168654973216444569835037259588641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (93115477928706988980625 : Int) * (93115477928706988980625 : Int) * (12864864450283243168654973216444569835037259588641 : Int) = (8670492229891518406825952647708725176625390625 : Int) * 3586762391110295330634129 * 3586762391110295330634129 := rfl
  have hBridge15 : (q11EdgeS001G011082E0LogP1 * (q11EdgeS001G011082E0LogY ^ 2)) = N3.frac (8670492229891518406825952647708725176625390625) (12864864450283243168654973216444569835037259588641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (12864864450283243168654973216444569835037259588641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (12864864450283243168654973216444569835037259588641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8670492229891518406825952647708725176625390625 : Int) * 12864864450283243168654973216444569835037259588641 = (8670492229891518406825952647708725176625390625 : Int) * 12864864450283243168654973216444569835037259588641 := rfl
  have hBridge19 : (q11EdgeS001G011082E0LogP1 * (q11EdgeS001G011082E0LogY ^ 2)) = q11EdgeS001G011082E0LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G011082E0LogY ^ 2) 1 q11EdgeS001G011082E0LogP1 q11EdgeS001G011082E0LogP2 q11EdgeS001G011082E0LogP1_exact hBridge19
theorem q11EdgeS001G011082E0LogP3_exact : (q11EdgeS001G011082E0LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G011082E0LogP3 := by
  have hBridge1 : q11EdgeS001G011082E0LogP3 = N3.frac (807357027863489126508335706058070263261277573621106282995461181640625) (46143211977007760372946570515606394454829641543675928334178165732215328689) := rfl
  have hBridge2 : q11EdgeS001G011082E0LogP2 = N3.frac (8670492229891518406825952647708725176625390625) (12864864450283243168654973216444569835037259588641) := rfl
  have hBridge3 : q11EdgeS001G011082E0LogY = N3.frac (-305148288425) (1893874967127) := rfl
  have hInt4 : (1893874967127 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1893874967127 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3586762391110295330634129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-305148288425 : Int) * (-305148288425 : Int) * (3586762391110295330634129 : Int) = (93115477928706988980625 : Int) * 1893874967127 * 1893874967127 := rfl
  have hBridge8 : (q11EdgeS001G011082E0LogY * q11EdgeS001G011082E0LogY) = N3.frac (93115477928706988980625) (3586762391110295330634129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G011082E0LogY ^ 2) = (q11EdgeS001G011082E0LogY * q11EdgeS001G011082E0LogY) := pow_two q11EdgeS001G011082E0LogY
  have hBridge10 : (q11EdgeS001G011082E0LogY ^ 2) = N3.frac (93115477928706988980625) (3586762391110295330634129) := hBridge9.trans hBridge8
  have hInt11 : (12864864450283243168654973216444569835037259588641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3586762391110295330634129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (46143211977007760372946570515606394454829641543675928334178165732215328689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (8670492229891518406825952647708725176625390625 : Int) * (93115477928706988980625 : Int) * (46143211977007760372946570515606394454829641543675928334178165732215328689 : Int) = (807357027863489126508335706058070263261277573621106282995461181640625 : Int) * 12864864450283243168654973216444569835037259588641 * 3586762391110295330634129 := rfl
  have hBridge15 : (q11EdgeS001G011082E0LogP2 * (q11EdgeS001G011082E0LogY ^ 2)) = N3.frac (807357027863489126508335706058070263261277573621106282995461181640625) (46143211977007760372946570515606394454829641543675928334178165732215328689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (46143211977007760372946570515606394454829641543675928334178165732215328689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (46143211977007760372946570515606394454829641543675928334178165732215328689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (807357027863489126508335706058070263261277573621106282995461181640625 : Int) * 46143211977007760372946570515606394454829641543675928334178165732215328689 = (807357027863489126508335706058070263261277573621106282995461181640625 : Int) * 46143211977007760372946570515606394454829641543675928334178165732215328689 := rfl
  have hBridge19 : (q11EdgeS001G011082E0LogP2 * (q11EdgeS001G011082E0LogY ^ 2)) = q11EdgeS001G011082E0LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G011082E0LogY ^ 2) 2 q11EdgeS001G011082E0LogP2 q11EdgeS001G011082E0LogP3 q11EdgeS001G011082E0LogP2_exact hBridge19
theorem q11EdgeS001G011082E0LogP4_exact : (q11EdgeS001G011082E0LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G011082E0LogP4 := by
  have hBridge1 : q11EdgeS001G011082E0LogP4 = N3.frac (75177435508609195278584571044670437411369925936075233149015546704238159887934863433837890625) (165504737324161572442349665188469513334617219841864576358129636432799121882261982765415696536226881) := rfl
  have hBridge2 : q11EdgeS001G011082E0LogP3 = N3.frac (807357027863489126508335706058070263261277573621106282995461181640625) (46143211977007760372946570515606394454829641543675928334178165732215328689) := rfl
  have hBridge3 : q11EdgeS001G011082E0LogY = N3.frac (-305148288425) (1893874967127) := rfl
  have hInt4 : (1893874967127 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1893874967127 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3586762391110295330634129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-305148288425 : Int) * (-305148288425 : Int) * (3586762391110295330634129 : Int) = (93115477928706988980625 : Int) * 1893874967127 * 1893874967127 := rfl
  have hBridge8 : (q11EdgeS001G011082E0LogY * q11EdgeS001G011082E0LogY) = N3.frac (93115477928706988980625) (3586762391110295330634129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G011082E0LogY ^ 2) = (q11EdgeS001G011082E0LogY * q11EdgeS001G011082E0LogY) := pow_two q11EdgeS001G011082E0LogY
  have hBridge10 : (q11EdgeS001G011082E0LogY ^ 2) = N3.frac (93115477928706988980625) (3586762391110295330634129) := hBridge9.trans hBridge8
  have hInt11 : (46143211977007760372946570515606394454829641543675928334178165732215328689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3586762391110295330634129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (165504737324161572442349665188469513334617219841864576358129636432799121882261982765415696536226881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (807357027863489126508335706058070263261277573621106282995461181640625 : Int) * (93115477928706988980625 : Int) * (165504737324161572442349665188469513334617219841864576358129636432799121882261982765415696536226881 : Int) = (75177435508609195278584571044670437411369925936075233149015546704238159887934863433837890625 : Int) * 46143211977007760372946570515606394454829641543675928334178165732215328689 * 3586762391110295330634129 := rfl
  have hBridge15 : (q11EdgeS001G011082E0LogP3 * (q11EdgeS001G011082E0LogY ^ 2)) = N3.frac (75177435508609195278584571044670437411369925936075233149015546704238159887934863433837890625) (165504737324161572442349665188469513334617219841864576358129636432799121882261982765415696536226881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (165504737324161572442349665188469513334617219841864576358129636432799121882261982765415696536226881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (165504737324161572442349665188469513334617219841864576358129636432799121882261982765415696536226881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (75177435508609195278584571044670437411369925936075233149015546704238159887934863433837890625 : Int) * 165504737324161572442349665188469513334617219841864576358129636432799121882261982765415696536226881 = (75177435508609195278584571044670437411369925936075233149015546704238159887934863433837890625 : Int) * 165504737324161572442349665188469513334617219841864576358129636432799121882261982765415696536226881 := rfl
  have hBridge19 : (q11EdgeS001G011082E0LogP3 * (q11EdgeS001G011082E0LogY ^ 2)) = q11EdgeS001G011082E0LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G011082E0LogY ^ 2) 3 q11EdgeS001G011082E0LogP3 q11EdgeS001G011082E0LogP4 q11EdgeS001G011082E0LogP3_exact hBridge19
theorem q11EdgeS001G011082E0LogP5_exact : (q11EdgeS001G011082E0LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G011082E0LogP5 := by
  have hBridge1 : q11EdgeS001G011082E0LogP5 = N3.frac (7000182836838692595437116729572866085588246238628145398956938652064673231187040144601623226157753262424468994140625) (593626167384891103368324865949925493347324550514258820503995611325499137599662399985291976712850291519725762023586745821649) := rfl
  have hBridge2 : q11EdgeS001G011082E0LogP4 = N3.frac (75177435508609195278584571044670437411369925936075233149015546704238159887934863433837890625) (165504737324161572442349665188469513334617219841864576358129636432799121882261982765415696536226881) := rfl
  have hBridge3 : q11EdgeS001G011082E0LogY = N3.frac (-305148288425) (1893874967127) := rfl
  have hInt4 : (1893874967127 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1893874967127 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3586762391110295330634129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-305148288425 : Int) * (-305148288425 : Int) * (3586762391110295330634129 : Int) = (93115477928706988980625 : Int) * 1893874967127 * 1893874967127 := rfl
  have hBridge8 : (q11EdgeS001G011082E0LogY * q11EdgeS001G011082E0LogY) = N3.frac (93115477928706988980625) (3586762391110295330634129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G011082E0LogY ^ 2) = (q11EdgeS001G011082E0LogY * q11EdgeS001G011082E0LogY) := pow_two q11EdgeS001G011082E0LogY
  have hBridge10 : (q11EdgeS001G011082E0LogY ^ 2) = N3.frac (93115477928706988980625) (3586762391110295330634129) := hBridge9.trans hBridge8
  have hInt11 : (165504737324161572442349665188469513334617219841864576358129636432799121882261982765415696536226881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3586762391110295330634129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (593626167384891103368324865949925493347324550514258820503995611325499137599662399985291976712850291519725762023586745821649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (75177435508609195278584571044670437411369925936075233149015546704238159887934863433837890625 : Int) * (93115477928706988980625 : Int) * (593626167384891103368324865949925493347324550514258820503995611325499137599662399985291976712850291519725762023586745821649 : Int) = (7000182836838692595437116729572866085588246238628145398956938652064673231187040144601623226157753262424468994140625 : Int) * 165504737324161572442349665188469513334617219841864576358129636432799121882261982765415696536226881 * 3586762391110295330634129 := rfl
  have hBridge15 : (q11EdgeS001G011082E0LogP4 * (q11EdgeS001G011082E0LogY ^ 2)) = N3.frac (7000182836838692595437116729572866085588246238628145398956938652064673231187040144601623226157753262424468994140625) (593626167384891103368324865949925493347324550514258820503995611325499137599662399985291976712850291519725762023586745821649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (593626167384891103368324865949925493347324550514258820503995611325499137599662399985291976712850291519725762023586745821649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (593626167384891103368324865949925493347324550514258820503995611325499137599662399985291976712850291519725762023586745821649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (7000182836838692595437116729572866085588246238628145398956938652064673231187040144601623226157753262424468994140625 : Int) * 593626167384891103368324865949925493347324550514258820503995611325499137599662399985291976712850291519725762023586745821649 = (7000182836838692595437116729572866085588246238628145398956938652064673231187040144601623226157753262424468994140625 : Int) * 593626167384891103368324865949925493347324550514258820503995611325499137599662399985291976712850291519725762023586745821649 := rfl
  have hBridge19 : (q11EdgeS001G011082E0LogP4 * (q11EdgeS001G011082E0LogY ^ 2)) = q11EdgeS001G011082E0LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G011082E0LogY ^ 2) 4 q11EdgeS001G011082E0LogP4 q11EdgeS001G011082E0LogP5 q11EdgeS001G011082E0LogP4_exact hBridge19
theorem q11EdgeS001G011082E0LogP6_exact : (q11EdgeS001G011082E0LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G011082E0LogP6 := by
  have hBridge1 : q11EdgeS001G011082E0LogP6 = N3.frac (651825370440566757794807084320107579543221955914717762107878778292821001883023142703593026338807280354737228205463471965849399566650390625) (2129196011555072425596788419016996361915309672939639515710668540137309359902479008374541830149605323794507951904724391782172172463038937140306458721) := rfl
  have hBridge2 : q11EdgeS001G011082E0LogP5 = N3.frac (7000182836838692595437116729572866085588246238628145398956938652064673231187040144601623226157753262424468994140625) (593626167384891103368324865949925493347324550514258820503995611325499137599662399985291976712850291519725762023586745821649) := rfl
  have hBridge3 : q11EdgeS001G011082E0LogY = N3.frac (-305148288425) (1893874967127) := rfl
  have hInt4 : (1893874967127 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1893874967127 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3586762391110295330634129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-305148288425 : Int) * (-305148288425 : Int) * (3586762391110295330634129 : Int) = (93115477928706988980625 : Int) * 1893874967127 * 1893874967127 := rfl
  have hBridge8 : (q11EdgeS001G011082E0LogY * q11EdgeS001G011082E0LogY) = N3.frac (93115477928706988980625) (3586762391110295330634129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G011082E0LogY ^ 2) = (q11EdgeS001G011082E0LogY * q11EdgeS001G011082E0LogY) := pow_two q11EdgeS001G011082E0LogY
  have hBridge10 : (q11EdgeS001G011082E0LogY ^ 2) = N3.frac (93115477928706988980625) (3586762391110295330634129) := hBridge9.trans hBridge8
  have hInt11 : (593626167384891103368324865949925493347324550514258820503995611325499137599662399985291976712850291519725762023586745821649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3586762391110295330634129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2129196011555072425596788419016996361915309672939639515710668540137309359902479008374541830149605323794507951904724391782172172463038937140306458721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7000182836838692595437116729572866085588246238628145398956938652064673231187040144601623226157753262424468994140625 : Int) * (93115477928706988980625 : Int) * (2129196011555072425596788419016996361915309672939639515710668540137309359902479008374541830149605323794507951904724391782172172463038937140306458721 : Int) = (651825370440566757794807084320107579543221955914717762107878778292821001883023142703593026338807280354737228205463471965849399566650390625 : Int) * 593626167384891103368324865949925493347324550514258820503995611325499137599662399985291976712850291519725762023586745821649 * 3586762391110295330634129 := rfl
  have hBridge15 : (q11EdgeS001G011082E0LogP5 * (q11EdgeS001G011082E0LogY ^ 2)) = N3.frac (651825370440566757794807084320107579543221955914717762107878778292821001883023142703593026338807280354737228205463471965849399566650390625) (2129196011555072425596788419016996361915309672939639515710668540137309359902479008374541830149605323794507951904724391782172172463038937140306458721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2129196011555072425596788419016996361915309672939639515710668540137309359902479008374541830149605323794507951904724391782172172463038937140306458721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2129196011555072425596788419016996361915309672939639515710668540137309359902479008374541830149605323794507951904724391782172172463038937140306458721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (651825370440566757794807084320107579543221955914717762107878778292821001883023142703593026338807280354737228205463471965849399566650390625 : Int) * 2129196011555072425596788419016996361915309672939639515710668540137309359902479008374541830149605323794507951904724391782172172463038937140306458721 = (651825370440566757794807084320107579543221955914717762107878778292821001883023142703593026338807280354737228205463471965849399566650390625 : Int) * 2129196011555072425596788419016996361915309672939639515710668540137309359902479008374541830149605323794507951904724391782172172463038937140306458721 := rfl
  have hBridge19 : (q11EdgeS001G011082E0LogP5 * (q11EdgeS001G011082E0LogY ^ 2)) = q11EdgeS001G011082E0LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G011082E0LogY ^ 2) 5 q11EdgeS001G011082E0LogP5 q11EdgeS001G011082E0LogP6 q11EdgeS001G011082E0LogP5_exact hBridge19
def q11EdgeS001G011082E0LogPositive : QI := ⟨((1928940449601 : Rat) / 1099511627776), ((964470224913 : Rat) / 549755813888)⟩
theorem q11EdgeS001G011082E0LogPositive_exact : logPos q11EdgeS001G011082E0LogArgument q11EdgeS001G011082E0LogK = q11EdgeS001G011082E0LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G011082E0LogArgument q11EdgeS001G011082E0LogK q11EdgeS001G011082E0LogDown q11EdgeS001G011082E0LogUp q11EdgeS001G011082E0LogY q11EdgeS001G011082E0LogH0 q11EdgeS001G011082E0LogP6 q11EdgeS001G011082E0LogPositive
    q11EdgeS001G011082E0LogDown_exact q11EdgeS001G011082E0LogUp_exact q11EdgeS001G011082E0LogY_exact q11EdgeS001G011082E0LogH0_exact q11EdgeS001G011082E0LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G011082E0LogDown = N3.frac (794363339351) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G011082E0LogUp = N3.frac (99295417419) (137438953472) := rfl
  have hBridge6 : q11EdgeS001G011082E0LogY = N3.frac (-305148288425) (1893874967127) := rfl
  have hBridge7 : q11EdgeS001G011082E0LogH0 = N3.frac (46111043148701381665788707451913230099489135256160401852752980259467187177761013921918505020234404808352942922993414580736348) (45709214888636614959361014678144262987743990389597929178807662072063433595174004798867482206889472447018883675816179428266973) := rfl
  have hBridge8 : q11EdgeS001G011082E0LogP6 = N3.frac (651825370440566757794807084320107579543221955914717762107878778292821001883023142703593026338807280354737228205463471965849399566650390625) (2129196011555072425596788419016996361915309672939639515710668540137309359902479008374541830149605323794507951904724391782172172463038937140306458721) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (794363339351 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 794363339350 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G011082E0LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1893874967127 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1893874967126 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-305148288425 : Int) * 1 < (0 : Int) * 1893874967127 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 305148288424 rfl
  have hBridge16 : q11EdgeS001G011082E0LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS001G011082E0LogY) = N3.frac (305148288425) (1893874967127) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-305148288425) (1893874967127))
  have hInt18 : (1893874967127 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (45709214888636614959361014678144262987743990389597929178807662072063433595174004798867482206889472447018883675816179428266973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (86567537844617648122008398114495830551277292602991582046261635111784860005118915764300093111402057043520260570684603739603847144954796571 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-305148288425 : Int) * (46111043148701381665788707451913230099489135256160401852752980259467187177761013921918505020234404808352942922993414580736348 : Int) * (86567537844617648122008398114495830551277292602991582046261635111784860005118915764300093111402057043520260570684603739603847144954796571 : Int) = (-14070705894317549376748099456644365156472302090300670562627770800494224569742879621966028399259298619567490676263157036858135568385171900 : Int) * 1893874967127 * 45709214888636614959361014678144262987743990389597929178807662072063433595174004798867482206889472447018883675816179428266973 := rfl
  have hBridge22 : (q11EdgeS001G011082E0LogY * q11EdgeS001G011082E0LogH0) = N3.frac (-14070705894317549376748099456644365156472302090300670562627770800494224569742879621966028399259298619567490676263157036858135568385171900) (86567537844617648122008398114495830551277292602991582046261635111784860005118915764300093111402057043520260570684603739603847144954796571) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (86567537844617648122008398114495830551277292602991582046261635111784860005118915764300093111402057043520260570684603739603847144954796571 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (86567537844617648122008398114495830551277292602991582046261635111784860005118915764300093111402057043520260570684603739603847144954796571 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-14070705894317549376748099456644365156472302090300670562627770800494224569742879621966028399259298619567490676263157036858135568385171900 : Int) * (86567537844617648122008398114495830551277292602991582046261635111784860005118915764300093111402057043520260570684603739603847144954796571 : Int) = (-28141411788635098753496198913288730312944604180601341125255541600988449139485759243932056798518597239134981352526314073716271136770343800 : Int) * 1 * 86567537844617648122008398114495830551277292602991582046261635111784860005118915764300093111402057043520260570684603739603847144954796571 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS001G011082E0LogY * q11EdgeS001G011082E0LogH0)) = N3.frac (-28141411788635098753496198913288730312944604180601341125255541600988449139485759243932056798518597239134981352526314073716271136770343800) (86567537844617648122008398114495830551277292602991582046261635111784860005118915764300093111402057043520260570684603739603847144954796571) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1893874967127 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (2129196011555072425596788419016996361915309672939639515710668540137309359902479008374541830149605323794507951904724391782172172463038937140306458721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4032431026390802302177221820422588286576635701596584909271772581495739844051536843911142966278270200093347938316700004522456392068092041699118913896939657464567 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (305148288425 : Int) * (651825370440566757794807084320107579543221955914717762107878778292821001883023142703593026338807280354737228205463471965849399566650390625 : Int) * (4032431026390802302177221820422588286576635701596584909271772581495739844051536843911142966278270200093347938316700004522456392068092041699118913896939657464567 : Int) = (198903396141930534328036909133345482709483723157256930374165529403434372189498214060665939085052985756177192027525812704236914329077303409576416015625 : Int) * 1893874967127 * 2129196011555072425596788419016996361915309672939639515710668540137309359902479008374541830149605323794507951904724391782172172463038937140306458721 := rfl
  have hBridge32 : ((-q11EdgeS001G011082E0LogY) * q11EdgeS001G011082E0LogP6) = N3.frac (198903396141930534328036909133345482709483723157256930374165529403434372189498214060665939085052985756177192027525812704236914329077303409576416015625) (4032431026390802302177221820422588286576635701596584909271772581495739844051536843911142966278270200093347938316700004522456392068092041699118913896939657464567) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1893874967127 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1893874967127 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3586762391110295330634129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-305148288425 : Int) * (-305148288425 : Int) * (3586762391110295330634129 : Int) = (93115477928706988980625 : Int) * 1893874967127 * 1893874967127 := rfl
  have hBridge37 : (q11EdgeS001G011082E0LogY * q11EdgeS001G011082E0LogY) = N3.frac (93115477928706988980625) (3586762391110295330634129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS001G011082E0LogY ^ 2) = (q11EdgeS001G011082E0LogY * q11EdgeS001G011082E0LogY) := pow_two q11EdgeS001G011082E0LogY
  have hBridge39 : (q11EdgeS001G011082E0LogY ^ 2) = N3.frac (93115477928706988980625) (3586762391110295330634129) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3586762391110295330634129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3586762391110295330634129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3586762391110295330634129 - (93115477928706988980625 : Int) * 1) * (3586762391110295330634129 : Int) = (3493646913181588341653504 : Int) * 1 * 3586762391110295330634129 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS001G011082E0LogY ^ 2)) = N3.frac (3493646913181588341653504) (3586762391110295330634129) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (4032431026390802302177221820422588286576635701596584909271772581495739844051536843911142966278270200093347938316700004522456392068092041699118913896939657464567 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3586762391110295330634129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (3927745602241282800844233171249216377621361086130887239275830046033649772499706365288216941277994734465229360609373804604964041716843096718612154245934001160192 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3493646913181588341653504 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (198903396141930534328036909133345482709483723157256930374165529403434372189498214060665939085052985756177192027525812704236914329077303409576416015625 : Int) * 3586762391110295330634129 * (3927745602241282800844233171249216377621361086130887239275830046033649772499706365288216941277994734465229360609373804604964041716843096718612154245934001160192 : Int) = (198903396141930534328036909133345482709483723157256930374165529403434372189498214060665939085052985756177192027525812704236914329077303409576416015625 : Int) * 4032431026390802302177221820422588286576635701596584909271772581495739844051536843911142966278270200093347938316700004522456392068092041699118913896939657464567 * (3493646913181588341653504 : Int) := rfl
  have hBridge50 : (((-q11EdgeS001G011082E0LogY) * q11EdgeS001G011082E0LogP6) / ((1 : Rat) - (q11EdgeS001G011082E0LogY ^ 2))) = N3.frac (198903396141930534328036909133345482709483723157256930374165529403434372189498214060665939085052985756177192027525812704236914329077303409576416015625) (3927745602241282800844233171249216377621361086130887239275830046033649772499706365288216941277994734465229360609373804604964041716843096718612154245934001160192) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (3927745602241282800844233171249216377621361086130887239275830046033649772499706365288216941277994734465229360609373804604964041716843096718612154245934001160192 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (1963872801120641400422116585624608188810680543065443619637915023016824886249853182644108470638997367232614680304686902302482020858421548359306077122967000580096 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (198903396141930534328036909133345482709483723157256930374165529403434372189498214060665939085052985756177192027525812704236914329077303409576416015625 : Int) * (1963872801120641400422116585624608188810680543065443619637915023016824886249853182644108470638997367232614680304686902302482020858421548359306077122967000580096 : Int) = (198903396141930534328036909133345482709483723157256930374165529403434372189498214060665939085052985756177192027525812704236914329077303409576416015625 : Int) * 1 * 3927745602241282800844233171249216377621361086130887239275830046033649772499706365288216941277994734465229360609373804604964041716843096718612154245934001160192 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS001G011082E0LogY) * q11EdgeS001G011082E0LogP6) / ((1 : Rat) - (q11EdgeS001G011082E0LogY ^ 2)))) = N3.frac (198903396141930534328036909133345482709483723157256930374165529403434372189498214060665939085052985756177192027525812704236914329077303409576416015625) (1963872801120641400422116585624608188810680543065443619637915023016824886249853182644108470638997367232614680304686902302482020858421548359306077122967000580096) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge61 : (q11EdgeS001G011082E0LogK : Rat) = (3 : Rat) := by simp only [q11EdgeS001G011082E0LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS001G011082E0LogK : Rat) = N3.frac (3) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (3 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS001G011082E0LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((99295417419 : Int) * 1099511627776 - (794363339351 : Int) * 137438953472) * (1099511627776 : Int) = (1 : Int) * 137438953472 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS001G011082E0LogUp - q11EdgeS001G011082E0LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (794363339351 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (794363339351 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (794363339351 : Int) = (1 : Int) * 1099511627776 * (794363339351 : Int) := rfl
  have hBridge77 : ((q11EdgeS001G011082E0LogUp - q11EdgeS001G011082E0LogDown) / q11EdgeS001G011082E0LogDown) = N3.frac (1) (794363339351) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (86567537844617648122008398114495830551277292602991582046261635111784860005118915764300093111402057043520260570684603739603847144954796571 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (1963872801120641400422116585624608188810680543065443619637915023016824886249853182644108470638997367232614680304686902302482020858421548359306077122967000580096 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (151218205686289387832502977093094830538422401816039158712119456772295516241238695063596352239202797276911330383460891477291115606098459223666567938468459044667392 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-28141411788635098753496198913288730312944604180601341125255541600988449139485759243932056798518597239134981352526314073716271136770343800 : Int) * 1963872801120641400422116585624608188810680543065443619637915023016824886249853182644108470638997367232614680304686902302482020858421548359306077122967000580096 - (198903396141930534328036909133345482709483723157256930374165529403434372189498214060665939085052985756177192027525812704236914329077303409576416015625 : Int) * 86567537844617648122008398114495830551277292602991582046261635111784860005118915764300093111402057043520260570684603739603847144954796571) * (151218205686289387832502977093094830538422401816039158712119456772295516241238695063596352239202797276911330383460891477291115606098459223666567938468459044667392 : Int) = (-49158078229284048273973030491850772814159264019489561592307074527903895222024898202510810630954626478199874187689104198090568318296821473179391503340185310540725 : Int) * 86567537844617648122008398114495830551277292602991582046261635111784860005118915764300093111402057043520260570684603739603847144954796571 * 1963872801120641400422116585624608188810680543065443619637915023016824886249853182644108470638997367232614680304686902302482020858421548359306077122967000580096 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS001G011082E0LogY * q11EdgeS001G011082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS001G011082E0LogY) * q11EdgeS001G011082E0LogP6) / ((1 : Rat) - (q11EdgeS001G011082E0LogY ^ 2))))) = N3.frac (-49158078229284048273973030491850772814159264019489561592307074527903895222024898202510810630954626478199874187689104198090568318296821473179391503340185310540725) (151218205686289387832502977093094830538422401816039158712119456772295516241238695063596352239202797276911330383460891477291115606098459223666567938468459044667392) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (3 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (2079441541679835928251 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS001G011082E0LogK : Rat) * L2.lo) = N3.frac (2079441541679835928251) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (151218205686289387832502977093094830538422401816039158712119456772295516241238695063596352239202797276911330383460891477291115606098459223666567938468459044667392 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (72106459468025869289638031527087607640467835338611201625880936037204511757487628490255523795701407087760605994921155680318410685586194621880802125200490496000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-49158078229284048273973030491850772814159264019489561592307074527903895222024898202510810630954626478199874187689104198090568318296821473179391503340185310540725 : Int) * 1000000000000000000000 + (2079441541679835928251 : Int) * 151218205686289387832502977093094830538422401816039158712119456772295516241238695063596352239202797276911330383460891477291115606098459223666567938468459044667392) * (72106459468025869289638031527087607640467835338611201625880936037204511757487628490255523795701407087760605994921155680318410685586194621880802125200490496000000000000000000000 : Int) = (126500768915687603074828530579863666725443262426011104953816448994627010229319769016890924346891401532043086273307667861051993636454528731171979286018416589432661418365528636871 : Int) * 151218205686289387832502977093094830538422401816039158712119456772295516241238695063596352239202797276911330383460891477291115606098459223666567938468459044667392 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS001G011082E0LogY * q11EdgeS001G011082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS001G011082E0LogY) * q11EdgeS001G011082E0LogP6) / ((1 : Rat) - (q11EdgeS001G011082E0LogY ^ 2))))) + ((q11EdgeS001G011082E0LogK : Rat) * L2.lo)) = N3.frac (126500768915687603074828530579863666725443262426011104953816448994627010229319769016890924346891401532043086273307667861051993636454528731171979286018416589432661418365528636871) (72106459468025869289638031527087607640467835338611201625880936037204511757487628490255523795701407087760605994921155680318410685586194621880802125200490496000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (86567537844617648122008398114495830551277292602991582046261635111784860005118915764300093111402057043520260570684603739603847144954796571 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1963872801120641400422116585624608188810680543065443619637915023016824886249853182644108470638997367232614680304686902302482020858421548359306077122967000580096 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (50406068562096462610834325697698276846140800605346386237373152257431838747079565021198784079734265758970443461153630492430371868699486407888855979489486348222464 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-28141411788635098753496198913288730312944604180601341125255541600988449139485759243932056798518597239134981352526314073716271136770343800 : Int) * 1963872801120641400422116585624608188810680543065443619637915023016824886249853182644108470638997367232614680304686902302482020858421548359306077122967000580096 + (198903396141930534328036909133345482709483723157256930374165529403434372189498214060665939085052985756177192027525812704236914329077303409576416015625 : Int) * 86567537844617648122008398114495830551277292602991582046261635111784860005118915764300093111402057043520260570684603739603847144954796571) * (50406068562096462610834325697698276846140800605346386237373152257431838747079565021198784079734265758970443461153630492430371868699486407888855979489486348222464 : Int) = (-16386026066217641756038576068444362935874686560743022742029835750094134564632001628442695221870690619700571460412605541950531053948112222167162259421805748044825 : Int) * 86567537844617648122008398114495830551277292602991582046261635111784860005118915764300093111402057043520260570684603739603847144954796571 * 1963872801120641400422116585624608188810680543065443619637915023016824886249853182644108470638997367232614680304686902302482020858421548359306077122967000580096 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS001G011082E0LogY * q11EdgeS001G011082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS001G011082E0LogY) * q11EdgeS001G011082E0LogP6) / ((1 : Rat) - (q11EdgeS001G011082E0LogY ^ 2))))) = N3.frac (-16386026066217641756038576068444362935874686560743022742029835750094134564632001628442695221870690619700571460412605541950531053948112222167162259421805748044825) (50406068562096462610834325697698276846140800605346386237373152257431838747079565021198784079734265758970443461153630492430371868699486407888855979489486348222464) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (50406068562096462610834325697698276846140800605346386237373152257431838747079565021198784079734265758970443461153630492430371868699486407888855979489486348222464 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (794363339351 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (50406068562096462610834325697698276846140800605346386237373152257431838747079565021198784079734265758970443461153630492430371868699486407888855979489486348222464 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-16386026066217641756038576068444362935874686560743022742029835750094134564632001628442695221870690619700571460412605541950531053948112222167162259421805748044825 : Int) * 794363339351 + (1 : Int) * 50406068562096462610834325697698276846140800605346386237373152257431838747079565021198784079734265758970443461153630492430371868699486407888855979489486348222464) * (50406068562096462610834325697698276846140800605346386237373152257431838747079565021198784079734265758970443461153630492430371868699486407888855979489486348222464 : Int) = (-16386026066154187079739845379879718773700545520829022763745928071092194173060443010346068169361054738016394100248928363434991654371823313626001500352659645940761 : Int) * 50406068562096462610834325697698276846140800605346386237373152257431838747079565021198784079734265758970443461153630492430371868699486407888855979489486348222464 * 794363339351 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS001G011082E0LogY * q11EdgeS001G011082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS001G011082E0LogY) * q11EdgeS001G011082E0LogP6) / ((1 : Rat) - (q11EdgeS001G011082E0LogY ^ 2))))) + ((q11EdgeS001G011082E0LogUp - q11EdgeS001G011082E0LogDown) / q11EdgeS001G011082E0LogDown)) = N3.frac (-16386026066154187079739845379879718773700545520829022763745928071092194173060443010346068169361054738016394100248928363434991654371823313626001500352659645940761) (50406068562096462610834325697698276846140800605346386237373152257431838747079565021198784079734265758970443461153630492430371868699486407888855979489486348222464) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (3 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (1039720770839917964127 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS001G011082E0LogK : Rat) * L2.hi) = N3.frac (1039720770839917964127) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (50406068562096462610834325697698276846140800605346386237373152257431838747079565021198784079734265758970443461153630492430371868699486407888855979489486348222464 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (24035486489341956429879343842362535880155945112870400541960312012401503919162542830085174598567135695920201998307051893439470228528731540626934041733496832000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-16386026066154187079739845379879718773700545520829022763745928071092194173060443010346068169361054738016394100248928363434991654371823313626001500352659645940761 : Int) * 500000000000000000000 + (1039720770839917964127 : Int) * 50406068562096462610834325697698276846140800605346386237373152257431838747079565021198784079734265758970443461153630492430371868699486407888855979489486348222464) * (24035486489341956429879343842362535880155945112870400541960312012401503919162542830085174598567135695920201998307051893439470228528731540626934041733496832000000000000000000000 : Int) = (42166922976794811121430389329893228698913562309188178152845800902375452349252436920023016682867554800521326606734538041712004010678867029248561708566760402957809203889133213203 : Int) * 50406068562096462610834325697698276846140800605346386237373152257431838747079565021198784079734265758970443461153630492430371868699486407888855979489486348222464 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS001G011082E0LogY * q11EdgeS001G011082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS001G011082E0LogY) * q11EdgeS001G011082E0LogP6) / ((1 : Rat) - (q11EdgeS001G011082E0LogY ^ 2))))) + ((q11EdgeS001G011082E0LogUp - q11EdgeS001G011082E0LogDown) / q11EdgeS001G011082E0LogDown)) + ((q11EdgeS001G011082E0LogK : Rat) * L2.hi)) = N3.frac (42166922976794811121430389329893228698913562309188178152845800902375452349252436920023016682867554800521326606734538041712004010678867029248561708566760402957809203889133213203) (24035486489341956429879343842362535880155945112870400541960312012401503919162542830085174598567135695920201998307051893439470228528731540626934041733496832000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (72106459468025869289638031527087607640467835338611201625880936037204511757487628490255523795701407087760605994921155680318410685586194621880802125200490496000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1928940449601 : Int) * 72106459468025869289638031527087607640467835338611201625880936037204511757487628490255523795701407087760605994921155680318410685586194621880802125200490496000000000000000000000 ≤ (126500768915687603074828530579863666725443262426011104953816448994627010229319769016890924346891401532043086273307667861051993636454528731171979286018416589432661418365528636871 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 13195367655257365543110877332580085115481431261466180306428522541705494789324549437808324981442619231885549027727580295715554448420213355113072541220344350955332892775621328896 rfl
  have hInt115 : (126500768915687603074828530579863666725443262426011104953816448994627010229319769016890924346891401532043086273307667861051993636454528731171979286018416589432661418365528636871 : Int) * 1099511627776 < ((1928940449601 : Int)+1) * 72106459468025869289638031527087607640467835338611201625880936037204511757487628490255523795701407087760605994921155680318410685586194621880802125200490496000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 58911091812768503746527154194507522524986404077145021319452413495499016968163079052447198814258787855875056967193575384602856237165981266767729583980146145044667107224378671103 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS001G011082E0LogY * q11EdgeS001G011082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS001G011082E0LogY) * q11EdgeS001G011082E0LogP6) / ((1 : Rat) - (q11EdgeS001G011082E0LogY ^ 2))))) + ((q11EdgeS001G011082E0LogK : Rat) * L2.lo))) = N3.frac (1928940449601) 1099511627776 := root129_rdn_cert (1928940449601 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (24035486489341956429879343842362535880155945112870400541960312012401503919162542830085174598567135695920201998307051893439470228528731540626934041733496832000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1928940449826 : Int)-1) * 24035486489341956429879343842362535880155945112870400541960312012401503919162542830085174598567135695920201998307051893439470228528731540626934041733496832000000000000000000000 < (42166922976794811121430389329893228698913562309188178152845800902375452349252436920023016682867554800521326606734538041712004010678867029248561708566760402957809203889133213203 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6894747177382787821691891626978440130054343594519436398135329294974370713941767141954620387957930854361958361411246552654608218960073321005752734830028418975529086535784726527 rfl
  have hInt119 : (42166922976794811121430389329893228698913562309188178152845800902375452349252436920023016682867554800521326606734538041712004010678867029248561708566760402957809203889133213203 : Int) * 1099511627776 ≤ (1928940449826 : Int) * 24035486489341956429879343842362535880155945112870400541960312012401503919162542830085174598567135695920201998307051893439470228528731540626934041733496832000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 17140739311959168608187452215384095750101601518350964143824982717427133205220775688130554210609204841558243636895805340784862009568658219621181306903468413024470913464215273472 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS001G011082E0LogY * q11EdgeS001G011082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS001G011082E0LogY) * q11EdgeS001G011082E0LogP6) / ((1 : Rat) - (q11EdgeS001G011082E0LogY ^ 2))))) + ((q11EdgeS001G011082E0LogUp - q11EdgeS001G011082E0LogDown) / q11EdgeS001G011082E0LogDown)) + ((q11EdgeS001G011082E0LogK : Rat) * L2.hi))) = N3.frac (1928940449826) 1099511627776 := root129_rup_cert (1928940449826 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS001G011082E0LogPositive.lo = N3.frac (1928940449601) (1099511627776) := rfl
  have hBridge122 : q11EdgeS001G011082E0LogPositive.hi = N3.frac (964470224913) (549755813888) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1928940449601 : Int) * 1099511627776 = (1928940449601 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS001G011082E0LogY * q11EdgeS001G011082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS001G011082E0LogY) * q11EdgeS001G011082E0LogP6) / ((1 : Rat) - (q11EdgeS001G011082E0LogY ^ 2))))) + ((q11EdgeS001G011082E0LogK : Rat) * L2.lo))) = q11EdgeS001G011082E0LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1928940449826 : Int) * 549755813888 = (964470224913 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS001G011082E0LogY * q11EdgeS001G011082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS001G011082E0LogY) * q11EdgeS001G011082E0LogP6) / ((1 : Rat) - (q11EdgeS001G011082E0LogY ^ 2))))) + ((q11EdgeS001G011082E0LogUp - q11EdgeS001G011082E0LogDown) / q11EdgeS001G011082E0LogDown)) + ((q11EdgeS001G011082E0LogK : Rat) * L2.hi))) = q11EdgeS001G011082E0LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS001G011082E0LogValue : QI := ⟨((1928940449601 : Rat) / 1099511627776), ((964470224913 : Rat) / 549755813888)⟩
theorem q11EdgeS001G011082E0LogValue_exact : logI q11EdgeS001G011082E0LogArgument = q11EdgeS001G011082E0LogValue := by
  refine q11LogI082_exact q11EdgeS001G011082E0LogArgument q11EdgeS001G011082E0LogK q11EdgeS001G011082E0LogPositive q11EdgeS001G011082E0LogValue q11EdgeS001G011082E0LogK_exact q11EdgeS001G011082E0LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G011082E0LogArgument = N3.frac (144945564758891690809693585083421318468111841) (25078154723405459334410359353144696025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25078154723405459334410359353144696025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25078154723405459334410359353144696024999999 rfl
  have hInt7 : (0 : Int) * 25078154723405459334410359353144696025000000 < (144945564758891690809693585083421318468111841 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 144945564758891690809693585083421318468111840 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G011082E0LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G011082E0LogPositive.lo = N3.frac (1928940449601) (1099511627776) := rfl
  have hBridge10 : q11EdgeS001G011082E0LogPositive.hi = N3.frac (964470224913) (549755813888) := rfl
  have hBridge11 : q11EdgeS001G011082E0LogValue.lo = N3.frac (1928940449601) (1099511627776) := rfl
  have hBridge12 : q11EdgeS001G011082E0LogValue.hi = N3.frac (964470224913) (549755813888) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1928940449601 : Int) * 1099511627776 = (1928940449601 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS001G011082E0LogPositive.lo = q11EdgeS001G011082E0LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (964470224913 : Int) * 549755813888 = (964470224913 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS001G011082E0LogPositive.hi = q11EdgeS001G011082E0LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G011082E0AtanMagnitude : Rat := ((255975043235509408607 : Rat) / 9627881350000000000)
def q11EdgeS001G011082E0AtanReduced : Rat := ((9627881350000000000 : Rat) / 255975043235509408607)
def q11EdgeS001G011082E0AtanRatio : Rat := ((9627881350000000000 : Rat) / 255975043235509408607)
def q11EdgeS001G011082E0AtanDown : Rat := ((41355467163 : Rat) / 1099511627776)
def q11EdgeS001G011082E0AtanUp : Rat := ((10338866791 : Rat) / 274877906944)
def q11EdgeS001G011082E0AtanIndex : Nat := 0
theorem q11EdgeS001G011082E0AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G011082E0AtanArgument = q11EdgeS001G011082E0AtanMagnitude := by
  have hBridge1 : q11EdgeS001G011082E0AtanArgument = N3.frac (255975043235509408607) (9627881350000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (9627881350000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9627881349999999999 rfl
  have hInt5 : (0 : Int) * 9627881350000000000 ≤ (255975043235509408607 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 255975043235509408607 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G011082E0AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G011082E0AtanMagnitude = N3.frac (255975043235509408607) (9627881350000000000) := rfl
  have hInt8 : (9627881350000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (9627881350000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (255975043235509408607 : Int) * 9627881350000000000 = (255975043235509408607 : Int) * 9627881350000000000 := rfl
  have hBridge11 : q11EdgeS001G011082E0AtanArgument = q11EdgeS001G011082E0AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G011082E0AtanReduced_exact : q11AtanPArg082 q11EdgeS001G011082E0AtanMagnitude = q11EdgeS001G011082E0AtanReduced := by
  have hBridge1 : q11EdgeS001G011082E0AtanMagnitude = N3.frac (255975043235509408607) (9627881350000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (9627881350000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9627881349999999999 rfl
  have hInt5 : (1 : Int) * 9627881350000000000 < (255975043235509408607 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 246347161885509408606 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G011082E0AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (9627881350000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (255975043235509408607 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (255975043235509408607 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 9627881350000000000 * (255975043235509408607 : Int) = (9627881350000000000 : Int) * 1 * (255975043235509408607 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G011082E0AtanMagnitude) = N3.frac (9627881350000000000) (255975043235509408607) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G011082E0AtanReduced = N3.frac (9627881350000000000) (255975043235509408607) := rfl
  have hInt14 : (255975043235509408607 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (255975043235509408607 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9627881350000000000 : Int) * 255975043235509408607 = (9627881350000000000 : Int) * 255975043235509408607 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G011082E0AtanMagnitude) = q11EdgeS001G011082E0AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G011082E0AtanIndex_exact : atIdx q11EdgeS001G011082E0AtanReduced = q11EdgeS001G011082E0AtanIndex := by
  have hBridge1 : q11EdgeS001G011082E0AtanReduced = N3.frac (9627881350000000000) (255975043235509408607) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (255975043235509408607 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 255975043235509408606 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (9627881350000000000 : Int) * 8 < (1 : Int) * 255975043235509408607 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 178951992435509408606 rfl
  have hBridge13 : q11EdgeS001G011082E0AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS001G011082E0AtanIndex]
theorem q11EdgeS001G011082E0AtanRatio_exact : (q11EdgeS001G011082E0AtanReduced - (q11EdgeS001G011082E0AtanIndex : Rat) / 4) / (1 + q11EdgeS001G011082E0AtanReduced * ((q11EdgeS001G011082E0AtanIndex : Rat) / 4)) = q11EdgeS001G011082E0AtanRatio := by
  have hBridge1 : q11EdgeS001G011082E0AtanReduced = N3.frac (9627881350000000000) (255975043235509408607) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS001G011082E0AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS001G011082E0AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS001G011082E0AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G011082E0AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (255975043235509408607 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (255975043235509408607 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((9627881350000000000 : Int) * 1 - (0 : Int) * 255975043235509408607) * (255975043235509408607 : Int) = (9627881350000000000 : Int) * 255975043235509408607 * 1 := rfl
  have hBridge16 : (q11EdgeS001G011082E0AtanReduced - ((q11EdgeS001G011082E0AtanIndex : Rat) / (4 : Rat))) = N3.frac (9627881350000000000) (255975043235509408607) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (255975043235509408607 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (9627881350000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 255975043235509408607 * 1 := rfl
  have hBridge22 : (q11EdgeS001G011082E0AtanReduced * ((q11EdgeS001G011082E0AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G011082E0AtanReduced * ((q11EdgeS001G011082E0AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (255975043235509408607 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (255975043235509408607 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (9627881350000000000 : Int) * 1 * (255975043235509408607 : Int) = (9627881350000000000 : Int) * 255975043235509408607 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G011082E0AtanReduced - ((q11EdgeS001G011082E0AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G011082E0AtanReduced * ((q11EdgeS001G011082E0AtanIndex : Rat) / (4 : Rat))))) = N3.frac (9627881350000000000) (255975043235509408607) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G011082E0AtanRatio = N3.frac (9627881350000000000) (255975043235509408607) := rfl
  have hInt35 : (255975043235509408607 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (255975043235509408607 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (9627881350000000000 : Int) * 255975043235509408607 = (9627881350000000000 : Int) * 255975043235509408607 := rfl
  have hBridge38 : ((q11EdgeS001G011082E0AtanReduced - ((q11EdgeS001G011082E0AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G011082E0AtanReduced * ((q11EdgeS001G011082E0AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G011082E0AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G011082E0AtanDown_exact : rdn q11EdgeS001G011082E0AtanRatio = q11EdgeS001G011082E0AtanDown := by
  have hBridge1 : q11EdgeS001G011082E0AtanRatio = N3.frac (9627881350000000000) (255975043235509408607) := rfl
  have hInt2 : 0 < (255975043235509408607 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (41355467163 : Int) * 255975043235509408607 ≤ (9627881350000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 99077754375661928059 rfl
  have hInt4 : (9627881350000000000 : Int) * 1099511627776 < ((41355467163 : Int)+1) * 255975043235509408607 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 156897288859847480547 rfl
  have hBridge5 : (rdn q11EdgeS001G011082E0AtanRatio) = N3.frac (41355467163) 1099511627776 := root129_rdn_cert (41355467163 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G011082E0AtanDown = N3.frac (41355467163) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (41355467163 : Int) * 1099511627776 = (41355467163 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G011082E0AtanRatio) = q11EdgeS001G011082E0AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G011082E0AtanUp_exact : rup q11EdgeS001G011082E0AtanRatio = q11EdgeS001G011082E0AtanUp := by
  have hBridge1 : q11EdgeS001G011082E0AtanRatio = N3.frac (9627881350000000000) (255975043235509408607) := rfl
  have hInt2 : 0 < (255975043235509408607 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((41355467164 : Int)-1) * 255975043235509408607 < (9627881350000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 99077754375661928058 rfl
  have hInt4 : (9627881350000000000 : Int) * 1099511627776 ≤ (41355467164 : Int) * 255975043235509408607 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 156897288859847480548 rfl
  have hBridge5 : (rup q11EdgeS001G011082E0AtanRatio) = N3.frac (41355467164) 1099511627776 := root129_rup_cert (41355467164 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G011082E0AtanUp = N3.frac (10338866791) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (41355467164 : Int) * 274877906944 = (10338866791 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G011082E0AtanRatio) = q11EdgeS001G011082E0AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G011082E0AtanH0 : Rat := ((993697782959726712321241240923219915214220769152099064928911871855148043410119877952290630657828242929052296975137960415157 : Rat) / (385 * 2 ^ 400))
def q11EdgeS001G011082E0AtanH1 : Rat := ((821657679060057760943137512653193716481254770472480354408502653361108918423552635878318211652261961 : Rat) / (1155 * 2 ^ 320))
def q11EdgeS001G011082E0AtanH2 : Rat := ((135909898774509643244867710808160181502104530901190320281104395321167063557 : Rat) / (385 * 2 ^ 240))
def q11EdgeS001G011082E0AtanH3 : Rat := ((16058849060313623845314934272098696475565922279831 : Rat) / (77 * 2 ^ 160))
def q11EdgeS001G011082E0AtanH4 : Rat := ((13282791543782491180350815 : Rat) / (99 * 2 ^ 80))
def q11EdgeS001G011082E0AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G011082E0AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G011082E0AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G011082E0AtanP1 : Rat := ((1710274664269971268569 : Rat) / (1 * 2 ^ 80))
def q11EdgeS001G011082E0AtanP2 : Rat := ((2925039427243762937355884957484755127307761 : Rat) / (1 * 2 ^ 160))
def q11EdgeS001G011082E0AtanP3 : Rat := ((5002620824405755708569329053475967801068342142064907330849064009 : Rat) / (1 * 2 ^ 240))
def q11EdgeS001G011082E0AtanP4 : Rat := ((8555855650930520734274009631866624091699072764266517413018005631953717574376010833121 : Rat) / (1 * 2 ^ 320))
def q11EdgeS001G011082E0AtanP5 : Rat := ((14632863150937532839930475034985165948806094054464925331769588006943951083363758592726219599563362931473849 : Rat) / (1 * 2 ^ 400))
def q11EdgeS001G011082E0AtanP6 : Rat := ((25026215112778122890456239236290770501036313617448561594459145124328194477781535071808743848591616805738284412367481631379152081 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS001G011082E0AtanH6_exact : hsum (-q11EdgeS001G011082E0AtanDown ^ 2) 6 0 = q11EdgeS001G011082E0AtanH6 := by
  have hBridge1 : q11EdgeS001G011082E0AtanDown = N3.frac (41355467163) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (41355467163 : Int) * (41355467163 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1710274664269971268569 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G011082E0AtanDown * q11EdgeS001G011082E0AtanDown) = N3.frac (1710274664269971268569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G011082E0AtanDown ^ 2) = (q11EdgeS001G011082E0AtanDown * q11EdgeS001G011082E0AtanDown) := pow_two q11EdgeS001G011082E0AtanDown
  have hBridge8 : (q11EdgeS001G011082E0AtanDown ^ 2) = N3.frac (1710274664269971268569) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G011082E0AtanDown ^ 2)) = N3.frac (-1710274664269971268569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1710274664269971268569) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G011082E0AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G011082E0AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G011082E0AtanH5_exact : hsum (-q11EdgeS001G011082E0AtanDown ^ 2) 5 1 = q11EdgeS001G011082E0AtanH5 := by
  have hBridge1 : q11EdgeS001G011082E0AtanDown = N3.frac (41355467163) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (41355467163 : Int) * (41355467163 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1710274664269971268569 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G011082E0AtanDown * q11EdgeS001G011082E0AtanDown) = N3.frac (1710274664269971268569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G011082E0AtanDown ^ 2) = (q11EdgeS001G011082E0AtanDown * q11EdgeS001G011082E0AtanDown) := pow_two q11EdgeS001G011082E0AtanDown
  have hBridge8 : (q11EdgeS001G011082E0AtanDown ^ 2) = N3.frac (1710274664269971268569) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G011082E0AtanDown ^ 2)) = N3.frac (-1710274664269971268569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1710274664269971268569) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G011082E0AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G011082E0AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-1710274664269971268569 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G011082E0AtanDown ^ 2)) * q11EdgeS001G011082E0AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G011082E0AtanDown ^ 2)) * q11EdgeS001G011082E0AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G011082E0AtanDown ^ 2)) * q11EdgeS001G011082E0AtanH6)) = q11EdgeS001G011082E0AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G011082E0AtanDown ^ 2) 5 0 q11EdgeS001G011082E0AtanH6 q11EdgeS001G011082E0AtanH5 q11EdgeS001G011082E0AtanH6_exact hBridge33
private theorem root158SharedFracBridge_b2965a8d2135de32 : q11EdgeS001G011082E0AtanH4 = N3.frac (13282791543782491180350815) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G011082E0AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G011082E0AtanH4_exact : hsum (-q11EdgeS001G011082E0AtanDown ^ 2) 4 2 = q11EdgeS001G011082E0AtanH4 := by
  have hBridge1 : q11EdgeS001G011082E0AtanDown = N3.frac (41355467163) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (41355467163 : Int) * (41355467163 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1710274664269971268569 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G011082E0AtanDown * q11EdgeS001G011082E0AtanDown) = N3.frac (1710274664269971268569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G011082E0AtanDown ^ 2) = (q11EdgeS001G011082E0AtanDown * q11EdgeS001G011082E0AtanDown) := pow_two q11EdgeS001G011082E0AtanDown
  have hBridge8 : (q11EdgeS001G011082E0AtanDown ^ 2) = N3.frac (1710274664269971268569) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G011082E0AtanDown ^ 2)) = N3.frac (-1710274664269971268569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1710274664269971268569) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G011082E0AtanH4 = N3.frac (13282791543782491180350815) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_b2965a8d2135de32
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G011082E0AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-1710274664269971268569 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-1710274664269971268569 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G011082E0AtanDown ^ 2)) * q11EdgeS001G011082E0AtanH5) = N3.frac (-1710274664269971268569) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-1710274664269971268569 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13282791543782491180350815 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G011082E0AtanDown ^ 2)) * q11EdgeS001G011082E0AtanH5)) = N3.frac (13282791543782491180350815) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13282791543782491180350815 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13282791543782491180350815 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G011082E0AtanDown ^ 2)) * q11EdgeS001G011082E0AtanH5)) = q11EdgeS001G011082E0AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G011082E0AtanDown ^ 2) 4 1 q11EdgeS001G011082E0AtanH5 q11EdgeS001G011082E0AtanH4 q11EdgeS001G011082E0AtanH5_exact hBridge33
private theorem root158SharedFracBridge_5deb687b2175781f : q11EdgeS001G011082E0AtanH3 = N3.frac (16058849060313623845314934272098696475565922279831) (((77 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G011082E0AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G011082E0AtanH3_exact : hsum (-q11EdgeS001G011082E0AtanDown ^ 2) 3 3 = q11EdgeS001G011082E0AtanH3 := by
  have hBridge1 : q11EdgeS001G011082E0AtanDown = N3.frac (41355467163) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (41355467163 : Int) * (41355467163 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1710274664269971268569 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G011082E0AtanDown * q11EdgeS001G011082E0AtanDown) = N3.frac (1710274664269971268569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G011082E0AtanDown ^ 2) = (q11EdgeS001G011082E0AtanDown * q11EdgeS001G011082E0AtanDown) := pow_two q11EdgeS001G011082E0AtanDown
  have hBridge8 : (q11EdgeS001G011082E0AtanDown ^ 2) = N3.frac (1710274664269971268569) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G011082E0AtanDown ^ 2)) = N3.frac (-1710274664269971268569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1710274664269971268569) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G011082E0AtanH3 = N3.frac (16058849060313623845314934272098696475565922279831) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_5deb687b2175781f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G011082E0AtanH4 = N3.frac (13282791543782491180350815) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_b2965a8d2135de32
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-1710274664269971268569 : Int) * (13282791543782491180350815 : Int) * (((11 * 2 ^ 160 : Nat) : Int) : Int) = (-2524135760901179275085555397202391521333670415 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G011082E0AtanDown ^ 2)) * q11EdgeS001G011082E0AtanH4) = N3.frac (-2524135760901179275085555397202391521333670415) (((11 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 160 : Nat) : Int) + (-2524135760901179275085555397202391521333670415 : Int) * 7) * (((77 * 2 ^ 160 : Nat) : Int) : Int) = (16058849060313623845314934272098696475565922279831 : Int) * 7 * ((11 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G011082E0AtanDown ^ 2)) * q11EdgeS001G011082E0AtanH4)) = N3.frac (16058849060313623845314934272098696475565922279831) (((77 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (16058849060313623845314934272098696475565922279831 : Int) * ((77 * 2 ^ 160 : Nat) : Int) = (16058849060313623845314934272098696475565922279831 : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G011082E0AtanDown ^ 2)) * q11EdgeS001G011082E0AtanH4)) = q11EdgeS001G011082E0AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G011082E0AtanDown ^ 2) 3 2 q11EdgeS001G011082E0AtanH4 q11EdgeS001G011082E0AtanH3 q11EdgeS001G011082E0AtanH4_exact hBridge33
private theorem root158SharedFracBridge_c2b3615512a2c3aa : q11EdgeS001G011082E0AtanH2 = N3.frac (135909898774509643244867710808160181502104530901190320281104395321167063557) (((385 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G011082E0AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G011082E0AtanH2_exact : hsum (-q11EdgeS001G011082E0AtanDown ^ 2) 2 4 = q11EdgeS001G011082E0AtanH2 := by
  have hBridge1 : q11EdgeS001G011082E0AtanDown = N3.frac (41355467163) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (41355467163 : Int) * (41355467163 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1710274664269971268569 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G011082E0AtanDown * q11EdgeS001G011082E0AtanDown) = N3.frac (1710274664269971268569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G011082E0AtanDown ^ 2) = (q11EdgeS001G011082E0AtanDown * q11EdgeS001G011082E0AtanDown) := pow_two q11EdgeS001G011082E0AtanDown
  have hBridge8 : (q11EdgeS001G011082E0AtanDown ^ 2) = N3.frac (1710274664269971268569) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G011082E0AtanDown ^ 2)) = N3.frac (-1710274664269971268569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1710274664269971268569) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G011082E0AtanH2 = N3.frac (135909898774509643244867710808160181502104530901190320281104395321167063557) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_c2b3615512a2c3aa
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G011082E0AtanH3 = N3.frac (16058849060313623845314934272098696475565922279831) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_5deb687b2175781f
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-1710274664269971268569 : Int) * (16058849060313623845314934272098696475565922279831 : Int) * (((77 * 2 ^ 240 : Nat) : Int) : Int) = (-27465042685190026609239349808908843322345831646467898851856435672931839 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G011082E0AtanDown ^ 2)) * q11EdgeS001G011082E0AtanH3) = N3.frac (-27465042685190026609239349808908843322345831646467898851856435672931839) (((77 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 240 : Nat) : Int) + (-27465042685190026609239349808908843322345831646467898851856435672931839 : Int) * 5) * (((385 * 2 ^ 240 : Nat) : Int) : Int) = (135909898774509643244867710808160181502104530901190320281104395321167063557 : Int) * 5 * ((77 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G011082E0AtanDown ^ 2)) * q11EdgeS001G011082E0AtanH3)) = N3.frac (135909898774509643244867710808160181502104530901190320281104395321167063557) (((385 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (135909898774509643244867710808160181502104530901190320281104395321167063557 : Int) * ((385 * 2 ^ 240 : Nat) : Int) = (135909898774509643244867710808160181502104530901190320281104395321167063557 : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G011082E0AtanDown ^ 2)) * q11EdgeS001G011082E0AtanH3)) = q11EdgeS001G011082E0AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G011082E0AtanDown ^ 2) 2 3 q11EdgeS001G011082E0AtanH3 q11EdgeS001G011082E0AtanH2 q11EdgeS001G011082E0AtanH3_exact hBridge33
private theorem root158SharedFracBridge_6312da45fcb8673b : q11EdgeS001G011082E0AtanH1 = N3.frac (821657679060057760943137512653193716481254770472480354408502653361108918423552635878318211652261961) (((1155 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G011082E0AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G011082E0AtanH1_exact : hsum (-q11EdgeS001G011082E0AtanDown ^ 2) 1 5 = q11EdgeS001G011082E0AtanH1 := by
  have hBridge1 : q11EdgeS001G011082E0AtanDown = N3.frac (41355467163) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (41355467163 : Int) * (41355467163 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1710274664269971268569 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G011082E0AtanDown * q11EdgeS001G011082E0AtanDown) = N3.frac (1710274664269971268569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G011082E0AtanDown ^ 2) = (q11EdgeS001G011082E0AtanDown * q11EdgeS001G011082E0AtanDown) := pow_two q11EdgeS001G011082E0AtanDown
  have hBridge8 : (q11EdgeS001G011082E0AtanDown ^ 2) = N3.frac (1710274664269971268569) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G011082E0AtanDown ^ 2)) = N3.frac (-1710274664269971268569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1710274664269971268569) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G011082E0AtanH1 = N3.frac (821657679060057760943137512653193716481254770472480354408502653361108918423552635878318211652261961) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_6312da45fcb8673b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G011082E0AtanH2 = N3.frac (135909898774509643244867710808160181502104530901190320281104395321167063557) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_c2b3615512a2c3aa
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-1710274664269971268569 : Int) * (135909898774509643244867710808160181502104530901190320281104395321167063557 : Int) * (((385 * 2 ^ 320 : Nat) : Int) : Int) = (-232443256497540259648614740694615880262156878276987340369455216815225333997991960174063939439933 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G011082E0AtanDown ^ 2)) * q11EdgeS001G011082E0AtanH2) = N3.frac (-232443256497540259648614740694615880262156878276987340369455216815225333997991960174063939439933) (((385 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 320 : Nat) : Int) + (-232443256497540259648614740694615880262156878276987340369455216815225333997991960174063939439933 : Int) * 3) * (((1155 * 2 ^ 320 : Nat) : Int) : Int) = (821657679060057760943137512653193716481254770472480354408502653361108918423552635878318211652261961 : Int) * 3 * ((385 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G011082E0AtanDown ^ 2)) * q11EdgeS001G011082E0AtanH2)) = N3.frac (821657679060057760943137512653193716481254770472480354408502653361108918423552635878318211652261961) (((1155 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (821657679060057760943137512653193716481254770472480354408502653361108918423552635878318211652261961 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) = (821657679060057760943137512653193716481254770472480354408502653361108918423552635878318211652261961 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G011082E0AtanDown ^ 2)) * q11EdgeS001G011082E0AtanH2)) = q11EdgeS001G011082E0AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G011082E0AtanDown ^ 2) 1 4 q11EdgeS001G011082E0AtanH2 q11EdgeS001G011082E0AtanH1 q11EdgeS001G011082E0AtanH2_exact hBridge33
private theorem root158SharedFracBridge_cfe1459562d0bfe3 : q11EdgeS001G011082E0AtanH0 = N3.frac (993697782959726712321241240923219915214220769152099064928911871855148043410119877952290630657828242929052296975137960415157) (((385 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G011082E0AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G011082E0AtanH0_exact : hsum (-q11EdgeS001G011082E0AtanDown ^ 2) 0 6 = q11EdgeS001G011082E0AtanH0 := by
  have hBridge1 : q11EdgeS001G011082E0AtanDown = N3.frac (41355467163) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (41355467163 : Int) * (41355467163 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1710274664269971268569 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G011082E0AtanDown * q11EdgeS001G011082E0AtanDown) = N3.frac (1710274664269971268569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G011082E0AtanDown ^ 2) = (q11EdgeS001G011082E0AtanDown * q11EdgeS001G011082E0AtanDown) := pow_two q11EdgeS001G011082E0AtanDown
  have hBridge8 : (q11EdgeS001G011082E0AtanDown ^ 2) = N3.frac (1710274664269971268569) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G011082E0AtanDown ^ 2)) = N3.frac (-1710274664269971268569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1710274664269971268569) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G011082E0AtanH0 = N3.frac (993697782959726712321241240923219915214220769152099064928911871855148043410119877952290630657828242929052296975137960415157) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_cfe1459562d0bfe3
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G011082E0AtanH1 = N3.frac (821657679060057760943137512653193716481254770472480354408502653361108918423552635878318211652261961) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_6312da45fcb8673b
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-1710274664269971268569 : Int) * (821657679060057760943137512653193716481254770472480354408502653361108918423552635878318211652261961 : Int) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (-468420103733094696287640297939656402715961087151987510891980413001291066363981980122830355024822173770424234369824534603 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G011082E0AtanDown ^ 2)) * q11EdgeS001G011082E0AtanH1) = N3.frac (-468420103733094696287640297939656402715961087151987510891980413001291066363981980122830355024822173770424234369824534603) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 400 : Nat) : Int) + (-468420103733094696287640297939656402715961087151987510891980413001291066363981980122830355024822173770424234369824534603 : Int) * 1) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (993697782959726712321241240923219915214220769152099064928911871855148043410119877952290630657828242929052296975137960415157 : Int) * 1 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G011082E0AtanDown ^ 2)) * q11EdgeS001G011082E0AtanH1)) = N3.frac (993697782959726712321241240923219915214220769152099064928911871855148043410119877952290630657828242929052296975137960415157) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (993697782959726712321241240923219915214220769152099064928911871855148043410119877952290630657828242929052296975137960415157 : Int) * ((385 * 2 ^ 400 : Nat) : Int) = (993697782959726712321241240923219915214220769152099064928911871855148043410119877952290630657828242929052296975137960415157 : Int) * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G011082E0AtanDown ^ 2)) * q11EdgeS001G011082E0AtanH1)) = q11EdgeS001G011082E0AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G011082E0AtanDown ^ 2) 0 5 q11EdgeS001G011082E0AtanH1 q11EdgeS001G011082E0AtanH0 q11EdgeS001G011082E0AtanH1_exact hBridge33
theorem q11EdgeS001G011082E0AtanP0_exact : (q11EdgeS001G011082E0AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G011082E0AtanP0 := by
  have hBridge1 : q11EdgeS001G011082E0AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G011082E0AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_aec9688e9101e9b9 : q11EdgeS001G011082E0AtanP1 = N3.frac (1710274664269971268569) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G011082E0AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G011082E0AtanP1_exact : (q11EdgeS001G011082E0AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G011082E0AtanP1 := by
  have hBridge1 : q11EdgeS001G011082E0AtanP1 = N3.frac (1710274664269971268569) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_aec9688e9101e9b9
  have hBridge2 : q11EdgeS001G011082E0AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G011082E0AtanDown = N3.frac (41355467163) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (41355467163 : Int) * (41355467163 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1710274664269971268569 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G011082E0AtanDown * q11EdgeS001G011082E0AtanDown) = N3.frac (1710274664269971268569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G011082E0AtanDown ^ 2) = (q11EdgeS001G011082E0AtanDown * q11EdgeS001G011082E0AtanDown) := pow_two q11EdgeS001G011082E0AtanDown
  have hBridge10 : (q11EdgeS001G011082E0AtanDown ^ 2) = N3.frac (1710274664269971268569) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (1710274664269971268569 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1710274664269971268569 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G011082E0AtanP0 * (q11EdgeS001G011082E0AtanDown ^ 2)) = N3.frac (1710274664269971268569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1710274664269971268569 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (1710274664269971268569 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G011082E0AtanP0 * (q11EdgeS001G011082E0AtanDown ^ 2)) = q11EdgeS001G011082E0AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G011082E0AtanDown ^ 2) 0 q11EdgeS001G011082E0AtanP0 q11EdgeS001G011082E0AtanP1 q11EdgeS001G011082E0AtanP0_exact hBridge19
private theorem root158SharedFracBridge_72168b824bc898f1 : q11EdgeS001G011082E0AtanP2 = N3.frac (2925039427243762937355884957484755127307761) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G011082E0AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G011082E0AtanP2_exact : (q11EdgeS001G011082E0AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G011082E0AtanP2 := by
  have hBridge1 : q11EdgeS001G011082E0AtanP2 = N3.frac (2925039427243762937355884957484755127307761) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_72168b824bc898f1
  have hBridge2 : q11EdgeS001G011082E0AtanP1 = N3.frac (1710274664269971268569) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_aec9688e9101e9b9
  have hBridge3 : q11EdgeS001G011082E0AtanDown = N3.frac (41355467163) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (41355467163 : Int) * (41355467163 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1710274664269971268569 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G011082E0AtanDown * q11EdgeS001G011082E0AtanDown) = N3.frac (1710274664269971268569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G011082E0AtanDown ^ 2) = (q11EdgeS001G011082E0AtanDown * q11EdgeS001G011082E0AtanDown) := pow_two q11EdgeS001G011082E0AtanDown
  have hBridge10 : (q11EdgeS001G011082E0AtanDown ^ 2) = N3.frac (1710274664269971268569) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1710274664269971268569 : Int) * (1710274664269971268569 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (2925039427243762937355884957484755127307761 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G011082E0AtanP1 * (q11EdgeS001G011082E0AtanDown ^ 2)) = N3.frac (2925039427243762937355884957484755127307761) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2925039427243762937355884957484755127307761 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (2925039427243762937355884957484755127307761 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G011082E0AtanP1 * (q11EdgeS001G011082E0AtanDown ^ 2)) = q11EdgeS001G011082E0AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G011082E0AtanDown ^ 2) 1 q11EdgeS001G011082E0AtanP1 q11EdgeS001G011082E0AtanP2 q11EdgeS001G011082E0AtanP1_exact hBridge19
private theorem root158SharedFracBridge_813674374a817e48 : q11EdgeS001G011082E0AtanP3 = N3.frac (5002620824405755708569329053475967801068342142064907330849064009) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G011082E0AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G011082E0AtanP3_exact : (q11EdgeS001G011082E0AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G011082E0AtanP3 := by
  have hBridge1 : q11EdgeS001G011082E0AtanP3 = N3.frac (5002620824405755708569329053475967801068342142064907330849064009) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_813674374a817e48
  have hBridge2 : q11EdgeS001G011082E0AtanP2 = N3.frac (2925039427243762937355884957484755127307761) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_72168b824bc898f1
  have hBridge3 : q11EdgeS001G011082E0AtanDown = N3.frac (41355467163) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (41355467163 : Int) * (41355467163 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1710274664269971268569 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G011082E0AtanDown * q11EdgeS001G011082E0AtanDown) = N3.frac (1710274664269971268569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G011082E0AtanDown ^ 2) = (q11EdgeS001G011082E0AtanDown * q11EdgeS001G011082E0AtanDown) := pow_two q11EdgeS001G011082E0AtanDown
  have hBridge10 : (q11EdgeS001G011082E0AtanDown ^ 2) = N3.frac (1710274664269971268569) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2925039427243762937355884957484755127307761 : Int) * (1710274664269971268569 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (5002620824405755708569329053475967801068342142064907330849064009 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G011082E0AtanP2 * (q11EdgeS001G011082E0AtanDown ^ 2)) = N3.frac (5002620824405755708569329053475967801068342142064907330849064009) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5002620824405755708569329053475967801068342142064907330849064009 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (5002620824405755708569329053475967801068342142064907330849064009 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G011082E0AtanP2 * (q11EdgeS001G011082E0AtanDown ^ 2)) = q11EdgeS001G011082E0AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G011082E0AtanDown ^ 2) 2 q11EdgeS001G011082E0AtanP2 q11EdgeS001G011082E0AtanP3 q11EdgeS001G011082E0AtanP2_exact hBridge19
private theorem root158SharedFracBridge_01dfacb12a3304a7 : q11EdgeS001G011082E0AtanP4 = N3.frac (8555855650930520734274009631866624091699072764266517413018005631953717574376010833121) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G011082E0AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G011082E0AtanP4_exact : (q11EdgeS001G011082E0AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G011082E0AtanP4 := by
  have hBridge1 : q11EdgeS001G011082E0AtanP4 = N3.frac (8555855650930520734274009631866624091699072764266517413018005631953717574376010833121) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_01dfacb12a3304a7
  have hBridge2 : q11EdgeS001G011082E0AtanP3 = N3.frac (5002620824405755708569329053475967801068342142064907330849064009) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_813674374a817e48
  have hBridge3 : q11EdgeS001G011082E0AtanDown = N3.frac (41355467163) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (41355467163 : Int) * (41355467163 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1710274664269971268569 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G011082E0AtanDown * q11EdgeS001G011082E0AtanDown) = N3.frac (1710274664269971268569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G011082E0AtanDown ^ 2) = (q11EdgeS001G011082E0AtanDown * q11EdgeS001G011082E0AtanDown) := pow_two q11EdgeS001G011082E0AtanDown
  have hBridge10 : (q11EdgeS001G011082E0AtanDown ^ 2) = N3.frac (1710274664269971268569) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (5002620824405755708569329053475967801068342142064907330849064009 : Int) * (1710274664269971268569 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (8555855650930520734274009631866624091699072764266517413018005631953717574376010833121 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G011082E0AtanP3 * (q11EdgeS001G011082E0AtanDown ^ 2)) = N3.frac (8555855650930520734274009631866624091699072764266517413018005631953717574376010833121) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (8555855650930520734274009631866624091699072764266517413018005631953717574376010833121 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (8555855650930520734274009631866624091699072764266517413018005631953717574376010833121 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G011082E0AtanP3 * (q11EdgeS001G011082E0AtanDown ^ 2)) = q11EdgeS001G011082E0AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G011082E0AtanDown ^ 2) 3 q11EdgeS001G011082E0AtanP3 q11EdgeS001G011082E0AtanP4 q11EdgeS001G011082E0AtanP3_exact hBridge19
private theorem root158SharedFracBridge_3926da89a714c799 : q11EdgeS001G011082E0AtanP5 = N3.frac (14632863150937532839930475034985165948806094054464925331769588006943951083363758592726219599563362931473849) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G011082E0AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G011082E0AtanP5_exact : (q11EdgeS001G011082E0AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G011082E0AtanP5 := by
  have hBridge1 : q11EdgeS001G011082E0AtanP5 = N3.frac (14632863150937532839930475034985165948806094054464925331769588006943951083363758592726219599563362931473849) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_3926da89a714c799
  have hBridge2 : q11EdgeS001G011082E0AtanP4 = N3.frac (8555855650930520734274009631866624091699072764266517413018005631953717574376010833121) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_01dfacb12a3304a7
  have hBridge3 : q11EdgeS001G011082E0AtanDown = N3.frac (41355467163) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (41355467163 : Int) * (41355467163 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1710274664269971268569 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G011082E0AtanDown * q11EdgeS001G011082E0AtanDown) = N3.frac (1710274664269971268569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G011082E0AtanDown ^ 2) = (q11EdgeS001G011082E0AtanDown * q11EdgeS001G011082E0AtanDown) := pow_two q11EdgeS001G011082E0AtanDown
  have hBridge10 : (q11EdgeS001G011082E0AtanDown ^ 2) = N3.frac (1710274664269971268569) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (8555855650930520734274009631866624091699072764266517413018005631953717574376010833121 : Int) * (1710274664269971268569 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (14632863150937532839930475034985165948806094054464925331769588006943951083363758592726219599563362931473849 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G011082E0AtanP4 * (q11EdgeS001G011082E0AtanDown ^ 2)) = N3.frac (14632863150937532839930475034985165948806094054464925331769588006943951083363758592726219599563362931473849) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (14632863150937532839930475034985165948806094054464925331769588006943951083363758592726219599563362931473849 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (14632863150937532839930475034985165948806094054464925331769588006943951083363758592726219599563362931473849 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G011082E0AtanP4 * (q11EdgeS001G011082E0AtanDown ^ 2)) = q11EdgeS001G011082E0AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G011082E0AtanDown ^ 2) 4 q11EdgeS001G011082E0AtanP4 q11EdgeS001G011082E0AtanP5 q11EdgeS001G011082E0AtanP4_exact hBridge19
private theorem root158SharedFracBridge_c196fb95f0112930 : q11EdgeS001G011082E0AtanP6 = N3.frac (25026215112778122890456239236290770501036313617448561594459145124328194477781535071808743848591616805738284412367481631379152081) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS001G011082E0AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G011082E0AtanP6_exact : (q11EdgeS001G011082E0AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G011082E0AtanP6 := by
  have hBridge1 : q11EdgeS001G011082E0AtanP6 = N3.frac (25026215112778122890456239236290770501036313617448561594459145124328194477781535071808743848591616805738284412367481631379152081) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_c196fb95f0112930
  have hBridge2 : q11EdgeS001G011082E0AtanP5 = N3.frac (14632863150937532839930475034985165948806094054464925331769588006943951083363758592726219599563362931473849) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_3926da89a714c799
  have hBridge3 : q11EdgeS001G011082E0AtanDown = N3.frac (41355467163) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (41355467163 : Int) * (41355467163 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1710274664269971268569 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G011082E0AtanDown * q11EdgeS001G011082E0AtanDown) = N3.frac (1710274664269971268569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G011082E0AtanDown ^ 2) = (q11EdgeS001G011082E0AtanDown * q11EdgeS001G011082E0AtanDown) := pow_two q11EdgeS001G011082E0AtanDown
  have hBridge10 : (q11EdgeS001G011082E0AtanDown ^ 2) = N3.frac (1710274664269971268569) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (14632863150937532839930475034985165948806094054464925331769588006943951083363758592726219599563362931473849 : Int) * (1710274664269971268569 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (25026215112778122890456239236290770501036313617448561594459145124328194477781535071808743848591616805738284412367481631379152081 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G011082E0AtanP5 * (q11EdgeS001G011082E0AtanDown ^ 2)) = N3.frac (25026215112778122890456239236290770501036313617448561594459145124328194477781535071808743848591616805738284412367481631379152081) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (25026215112778122890456239236290770501036313617448561594459145124328194477781535071808743848591616805738284412367481631379152081 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (25026215112778122890456239236290770501036313617448561594459145124328194477781535071808743848591616805738284412367481631379152081 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G011082E0AtanP5 * (q11EdgeS001G011082E0AtanDown ^ 2)) = q11EdgeS001G011082E0AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G011082E0AtanDown ^ 2) 5 q11EdgeS001G011082E0AtanP5 q11EdgeS001G011082E0AtanP6 q11EdgeS001G011082E0AtanP5_exact hBridge19
def q11EdgeS001G011082E0AtanSeries : QI := ⟨((645847908332754370265254918704827429114587547034915694942099783377197194410397427278225406578507476743776233657737723516269148299608442970313032522761885144053 : Rat) / (5005 * 2 ^ 520)), ((645847908348378722556513989152108225483504413220356699825331734450509349296475749010357106861158207987046912973358473813758988107666126114127639992925401951243 : Rat) / (5005 * 2 ^ 520))⟩
def q11EdgeS001G011082E0AtanShifted : QI := ⟨((645847908332754370265254918704827429114587547034915694942099783377197194410397427278225406578507476743776233657737723516269148299608442970313032522761885144053 : Rat) / (5005 * 2 ^ 520)), ((645847908348378722556513989152108225483504413220356699825331734450509349296475749010357106861158207987046912973358473813758988107666126114127639992925401951243 : Rat) / (5005 * 2 ^ 520))⟩
def q11EdgeS001G011082E0AtanPositive : QI := ⟨((502378606049191224385207980721700258243096308610771238380452064513473675848633438660863244672146154875949253883817506999798190234141975575995643802486319688459611324586968673 : Rat) / (95462799072265625 * 2 ^ 520)), ((502378606049489235256659451119070883747163308044936180883700579838378218081549823277051118691099743411171387650361795642998936005632903985190668223129362659362909369344670111 : Rat) / (95462799072265625 * 2 ^ 520))⟩
def q11EdgeS001G011082E0AtanValue : QI := ⟨((421443211105 : Rat) / 274877906944), ((842886422211 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_406fc1db00cc2296 : q11EdgeS001G011082E0AtanSeries.lo = N3.frac (645847908332754370265254918704827429114587547034915694942099783377197194410397427278225406578507476743776233657737723516269148299608442970313032522761885144053) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G011082E0AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_3c69d50c7c8fc6dd : q11EdgeS001G011082E0AtanSeries.hi = N3.frac (645847908348378722556513989152108225483504413220356699825331734450509349296475749010357106861158207987046912973358473813758988107666126114127639992925401951243) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G011082E0AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G011082E0AtanSeries_exact : atser q11EdgeS001G011082E0AtanRatio = q11EdgeS001G011082E0AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G011082E0AtanRatio q11EdgeS001G011082E0AtanDown q11EdgeS001G011082E0AtanUp q11EdgeS001G011082E0AtanH0 q11EdgeS001G011082E0AtanP6 q11EdgeS001G011082E0AtanSeries
    q11EdgeS001G011082E0AtanDown_exact q11EdgeS001G011082E0AtanUp_exact q11EdgeS001G011082E0AtanH0_exact q11EdgeS001G011082E0AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G011082E0AtanDown = N3.frac (41355467163) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G011082E0AtanUp = N3.frac (10338866791) (274877906944) := rfl
  have hBridge6 : q11EdgeS001G011082E0AtanH0 = N3.frac (993697782959726712321241240923219915214220769152099064928911871855148043410119877952290630657828242929052296975137960415157) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_cfe1459562d0bfe3
  have hBridge7 : q11EdgeS001G011082E0AtanP6 = N3.frac (25026215112778122890456239236290770501036313617448561594459145124328194477781535071808743848591616805738284412367481631379152081) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_c196fb95f0112930
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (41355467163 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 41355467163 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS001G011082E0AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (41355467163 : Int) * (993697782959726712321241240923219915214220769152099064928911871855148043410119877952290630657828242929052296975137960415157 : Int) * (((385 * 2 ^ 440 : Nat) : Int) : Int) = (41094836033136879002855039646401593007869351129302236232190619845826438801750911154549522856802376989346409206265042149343819160989591 : Int) * 1099511627776 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G011082E0AtanDown * q11EdgeS001G011082E0AtanH0) = N3.frac (41094836033136879002855039646401593007869351129302236232190619845826438801750911154549522856802376989346409206265042149343819160989591) (((385 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (41355467163 : Int) * (25026215112778122890456239236290770501036313617448561594459145124328194477781535071808743848591616805738284412367481631379152081 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (1034970817310670002901041647824895157375576325276963732861238098934206199160972206749919353246708852606788570987618137695506194288578616203 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS001G011082E0AtanDown * q11EdgeS001G011082E0AtanP6) = N3.frac (1034970817310670002901041647824895157375576325276963732861238098934206199160972206749919353246708852606788570987618137695506194288578616203) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1034970817310670002901041647824895157375576325276963732861238098934206199160972206749919353246708852606788570987618137695506194288578616203 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (1034970817310670002901041647824895157375576325276963732861238098934206199160972206749919353246708852606788570987618137695506194288578616203 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS001G011082E0AtanDown * q11EdgeS001G011082E0AtanP6) / (13 : Rat)) = N3.frac (1034970817310670002901041647824895157375576325276963732861238098934206199160972206749919353246708852606788570987618137695506194288578616203) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : ((41094836033136879002855039646401593007869351129302236232190619845826438801750911154549522856802376989346409206265042149343819160989591 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (1034970817310670002901041647824895157375576325276963732861238098934206199160972206749919353246708852606788570987618137695506194288578616203 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (645847908332754370265254918704827429114587547034915694942099783377197194410397427278225406578507476743776233657737723516269148299608442970313032522761885144053 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS001G011082E0AtanDown * q11EdgeS001G011082E0AtanH0) - ((q11EdgeS001G011082E0AtanDown * q11EdgeS001G011082E0AtanP6) / (13 : Rat))) = N3.frac (645847908332754370265254918704827429114587547034915694942099783377197194410397427278225406578507476743776233657737723516269148299608442970313032522761885144053) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt37 : ((41094836033136879002855039646401593007869351129302236232190619845826438801750911154549522856802376989346409206265042149343819160989591 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (1034970817310670002901041647824895157375576325276963732861238098934206199160972206749919353246708852606788570987618137695506194288578616203 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (645847908332754371062182448034043331348389615860084966121293553840459268713550763457564179932456075941214135657703540023496347960074408995852802124967419620363 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS001G011082E0AtanDown * q11EdgeS001G011082E0AtanH0) + ((q11EdgeS001G011082E0AtanDown * q11EdgeS001G011082E0AtanP6) / (13 : Rat))) = N3.frac (645847908332754371062182448034043331348389615860084966121293553840459268713550763457564179932456075941214135657703540023496347960074408995852802124967419620363) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((10338866791 : Int) * 1099511627776 - (41355467163 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS001G011082E0AtanUp - q11EdgeS001G011082E0AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt47 : ((645847908332754371062182448034043331348389615860084966121293553840459268713550763457564179932456075941214135657703540023496347960074408995852802124967419620363 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 520 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (645847908348378722556513989152108225483504413220356699825331734450509349296475749010357106861158207987046912973358473813758988107666126114127639992925401951243 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS001G011082E0AtanDown * q11EdgeS001G011082E0AtanH0) + ((q11EdgeS001G011082E0AtanDown * q11EdgeS001G011082E0AtanP6) / (13 : Rat))) + (q11EdgeS001G011082E0AtanUp - q11EdgeS001G011082E0AtanDown)) = N3.frac (645847908348378722556513989152108225483504413220356699825331734450509349296475749010357106861158207987046912973358473813758988107666126114127639992925401951243) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS001G011082E0AtanSeries.lo = N3.frac (645847908332754370265254918704827429114587547034915694942099783377197194410397427278225406578507476743776233657737723516269148299608442970313032522761885144053) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_406fc1db00cc2296
  have hBridge52 : q11EdgeS001G011082E0AtanSeries.hi = N3.frac (645847908348378722556513989152108225483504413220356699825331734450509349296475749010357106861158207987046912973358473813758988107666126114127639992925401951243) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3c69d50c7c8fc6dd
  have hInt53 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt54 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (645847908332754370265254918704827429114587547034915694942099783377197194410397427278225406578507476743776233657737723516269148299608442970313032522761885144053 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (645847908332754370265254918704827429114587547034915694942099783377197194410397427278225406578507476743776233657737723516269148299608442970313032522761885144053 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS001G011082E0AtanDown * q11EdgeS001G011082E0AtanH0) - ((q11EdgeS001G011082E0AtanDown * q11EdgeS001G011082E0AtanP6) / (13 : Rat))) = q11EdgeS001G011082E0AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt58 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (645847908348378722556513989152108225483504413220356699825331734450509349296475749010357106861158207987046912973358473813758988107666126114127639992925401951243 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (645847908348378722556513989152108225483504413220356699825331734450509349296475749010357106861158207987046912973358473813758988107666126114127639992925401951243 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS001G011082E0AtanDown * q11EdgeS001G011082E0AtanH0) + ((q11EdgeS001G011082E0AtanDown * q11EdgeS001G011082E0AtanP6) / (13 : Rat))) + (q11EdgeS001G011082E0AtanUp - q11EdgeS001G011082E0AtanDown)) = q11EdgeS001G011082E0AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_61101541be64b091 : q11EdgeS001G011082E0AtanShifted.lo = N3.frac (645847908332754370265254918704827429114587547034915694942099783377197194410397427278225406578507476743776233657737723516269148299608442970313032522761885144053) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G011082E0AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_c1eafa9f62341353 : q11EdgeS001G011082E0AtanShifted.hi = N3.frac (645847908348378722556513989152108225483504413220356699825331734450509349296475749010357106861158207987046912973358473813758988107666126114127639992925401951243) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G011082E0AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G011082E0AtanShifted_exact : atanS q11EdgeS001G011082E0AtanReduced = q11EdgeS001G011082E0AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G011082E0AtanReduced q11EdgeS001G011082E0AtanRatio q11EdgeS001G011082E0AtanIndex q11EdgeS001G011082E0AtanSeries q11EdgeS001G011082E0AtanShifted
    q11EdgeS001G011082E0AtanIndex_exact q11EdgeS001G011082E0AtanRatio_exact q11EdgeS001G011082E0AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G011082E0AtanSeries.lo = N3.frac (645847908332754370265254918704827429114587547034915694942099783377197194410397427278225406578507476743776233657737723516269148299608442970313032522761885144053) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_406fc1db00cc2296
  have hBridge5 : q11EdgeS001G011082E0AtanSeries.hi = N3.frac (645847908348378722556513989152108225483504413220356699825331734450509349296475749010357106861158207987046912973358473813758988107666126114127639992925401951243) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3c69d50c7c8fc6dd
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt8 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt9 : ((0 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (645847908332754370265254918704827429114587547034915694942099783377197194410397427278225406578507476743776233657737723516269148299608442970313032522761885144053 : Int) * 1) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (645847908332754370265254918704827429114587547034915694942099783377197194410397427278225406578507476743776233657737723516269148299608442970313032522761885144053 : Int) * 1 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS001G011082E0AtanSeries.lo) = N3.frac (645847908332754370265254918704827429114587547034915694942099783377197194410397427278225406578507476743776233657737723516269148299608442970313032522761885144053) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt13 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt14 : ((0 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (645847908348378722556513989152108225483504413220356699825331734450509349296475749010357106861158207987046912973358473813758988107666126114127639992925401951243 : Int) * 1) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (645847908348378722556513989152108225483504413220356699825331734450509349296475749010357106861158207987046912973358473813758988107666126114127639992925401951243 : Int) * 1 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS001G011082E0AtanSeries.hi) = N3.frac (645847908348378722556513989152108225483504413220356699825331734450509349296475749010357106861158207987046912973358473813758988107666126114127639992925401951243) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS001G011082E0AtanShifted.lo = N3.frac (645847908332754370265254918704827429114587547034915694942099783377197194410397427278225406578507476743776233657737723516269148299608442970313032522761885144053) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_61101541be64b091
  have hBridge17 : q11EdgeS001G011082E0AtanShifted.hi = N3.frac (645847908348378722556513989152108225483504413220356699825331734450509349296475749010357106861158207987046912973358473813758988107666126114127639992925401951243) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c1eafa9f62341353
  have hInt18 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt19 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt20 : (645847908332754370265254918704827429114587547034915694942099783377197194410397427278225406578507476743776233657737723516269148299608442970313032522761885144053 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (645847908332754370265254918704827429114587547034915694942099783377197194410397427278225406578507476743776233657737723516269148299608442970313032522761885144053 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS001G011082E0AtanSeries.lo) = q11EdgeS001G011082E0AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt23 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt24 : (645847908348378722556513989152108225483504413220356699825331734450509349296475749010357106861158207987046912973358473813758988107666126114127639992925401951243 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (645847908348378722556513989152108225483504413220356699825331734450509349296475749010357106861158207987046912973358473813758988107666126114127639992925401951243 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS001G011082E0AtanSeries.hi) = q11EdgeS001G011082E0AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS001G011082E0AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_03def61044a70139 : q11EdgeS001G011082E0AtanPositive.lo = N3.frac (502378606049191224385207980721700258243096308610771238380452064513473675848633438660863244672146154875949253883817506999798190234141975575995643802486319688459611324586968673) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G011082E0AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_815e8578dfb375fc : q11EdgeS001G011082E0AtanPositive.hi = N3.frac (502378606049489235256659451119070883747163308044936180883700579838378218081549823277051118691099743411171387650361795642998936005632903985190668223129362659362909369344670111) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G011082E0AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G011082E0AtanPositive_exact : atanP q11EdgeS001G011082E0AtanMagnitude = q11EdgeS001G011082E0AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G011082E0AtanMagnitude q11EdgeS001G011082E0AtanReduced q11EdgeS001G011082E0AtanShifted q11EdgeS001G011082E0AtanPositive
    q11EdgeS001G011082E0AtanReduced_exact q11EdgeS001G011082E0AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G011082E0AtanMagnitude = N3.frac (255975043235509408607) (9627881350000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (9627881350000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9627881349999999999 rfl
  have hInt7 : (1 : Int) * 9627881350000000000 < (255975043235509408607 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 246347161885509408606 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G011082E0AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS001G011082E0AtanShifted.lo = N3.frac (645847908332754370265254918704827429114587547034915694942099783377197194410397427278225406578507476743776233657737723516269148299608442970313032522761885144053) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_61101541be64b091
  have hBridge24 : q11EdgeS001G011082E0AtanShifted.hi = N3.frac (645847908348378722556513989152108225483504413220356699825331734450509349296475749010357106861158207987046912973358473813758988107666126114127639992925401951243) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c1eafa9f62341353
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt33 : ((157079632679489661923 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) - (645847908348378722556513989152108225483504413220356699825331734450509349296475749010357106861158207987046912973358473813758988107666126114127639992925401951243 : Int) * 100000000000000000000) * (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) = (502378606049191224385207980721700258243096308610771238380452064513473675848633438660863244672146154875949253883817506999798190234141975575995643802486319688459611324586968673 : Int) * 100000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G011082E0AtanShifted.hi) = N3.frac (502378606049191224385207980721700258243096308610771238380452064513473675848633438660863244672146154875949253883817506999798190234141975575995643802486319688459611324586968673) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt42 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt43 : ((314159265358979323847 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) - (645847908332754370265254918704827429114587547034915694942099783377197194410397427278225406578507476743776233657737723516269148299608442970313032522761885144053 : Int) * 200000000000000000000) * (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) = (502378606049489235256659451119070883747163308044936180883700579838378218081549823277051118691099743411171387650361795642998936005632903985190668223129362659362909369344670111 : Int) * 200000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G011082E0AtanShifted.lo) = N3.frac (502378606049489235256659451119070883747163308044936180883700579838378218081549823277051118691099743411171387650361795642998936005632903985190668223129362659362909369344670111) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G011082E0AtanPositive.lo = N3.frac (502378606049191224385207980721700258243096308610771238380452064513473675848633438660863244672146154875949253883817506999798190234141975575995643802486319688459611324586968673) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_03def61044a70139
  have hBridge46 : q11EdgeS001G011082E0AtanPositive.hi = N3.frac (502378606049489235256659451119070883747163308044936180883700579838378218081549823277051118691099743411171387650361795642998936005632903985190668223129362659362909369344670111) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_815e8578dfb375fc
  have hInt47 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt48 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt49 : (502378606049191224385207980721700258243096308610771238380452064513473675848633438660863244672146154875949253883817506999798190234141975575995643802486319688459611324586968673 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) = (502378606049191224385207980721700258243096308610771238380452064513473675848633438660863244672146154875949253883817506999798190234141975575995643802486319688459611324586968673 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G011082E0AtanShifted.hi) = q11EdgeS001G011082E0AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt52 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt53 : (502378606049489235256659451119070883747163308044936180883700579838378218081549823277051118691099743411171387650361795642998936005632903985190668223129362659362909369344670111 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) = (502378606049489235256659451119070883747163308044936180883700579838378218081549823277051118691099743411171387650361795642998936005632903985190668223129362659362909369344670111 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G011082E0AtanShifted.lo) = q11EdgeS001G011082E0AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G011082E0AtanValue_exact : atanI q11EdgeS001G011082E0AtanArgument = q11EdgeS001G011082E0AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G011082E0AtanArgument q11EdgeS001G011082E0AtanMagnitude q11EdgeS001G011082E0AtanPositive q11EdgeS001G011082E0AtanValue
    q11EdgeS001G011082E0AtanMagnitude_exact q11EdgeS001G011082E0AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G011082E0AtanArgument = N3.frac (255975043235509408607) (9627881350000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (9627881350000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9627881349999999999 rfl
  have hInt7 : (0 : Int) * 9627881350000000000 ≤ (255975043235509408607 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 255975043235509408607 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G011082E0AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G011082E0AtanPositive.lo = N3.frac (502378606049191224385207980721700258243096308610771238380452064513473675848633438660863244672146154875949253883817506999798190234141975575995643802486319688459611324586968673) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_03def61044a70139
  have hBridge10 : q11EdgeS001G011082E0AtanPositive.hi = N3.frac (502378606049489235256659451119070883747163308044936180883700579838378218081549823277051118691099743411171387650361795642998936005632903985190668223129362659362909369344670111) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_815e8578dfb375fc
  have hInt11 : 0 < ((95462799072265625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt12 : (1685772844420 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) ≤ (502378606049191224385207980721700258243096308610771238380452064513473675848633438660863244672146154875949253883817506999798190234141975575995643802486319688459611324586968673 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 307805037259622655998940940724280272065437326696356606878030548459990810776236551203696183714215335424294503609884251869231198437987504779229784812264257528901416527748661248 rfl
  have hInt13 : (502378606049191224385207980721700258243096308610771238380452064513473675848633438660863244672146154875949253883817506999798190234141975575995643802486319688459611324586968673 : Int) * 1099511627776 < ((1685772844420 : Int)+1) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 19861362590781145189379347928162403071448542112554178549246917486432182243871371740119152527607670706509253471284511238791448942255623065408400799432280071098583472251338751 rfl
  have hBridge14 : (rdn q11EdgeS001G011082E0AtanPositive.lo) = N3.frac (1685772844420) 1099511627776 := root129_rdn_cert (1685772844420 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((95462799072265625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt16 : ((1685772844422 : Int)-1) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) < (502378606049489235256659451119070883747163308044936180883700579838378218081549823277051118691099743411171387650361795642998936005632903985190668223129362659362909369344670111 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 307805055773769359212274650415844652951318336907669074191827824843599594801742990672360054031012136690615523010357946710348180669247883515895112788367958207319828135344603135 rfl
  have hInt17 : (502378606049489235256659451119070883747163308044936180883700579838378218081549823277051118691099743411171387650361795642998936005632903985190668223129362659362909369344670111 : Int) * 1099511627776 ≤ (1685772844422 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 19861344076634441976045638236598022185567531901241711235449641102823398218364932271455282210810869440188234070810816397674466710995244328743072823328579392680171864655396864 rfl
  have hBridge18 : (rup q11EdgeS001G011082E0AtanPositive.hi) = N3.frac (1685772844422) 1099511627776 := root129_rup_cert (1685772844422 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G011082E0AtanValue.lo = N3.frac (421443211105) (274877906944) := rfl
  have hBridge20 : q11EdgeS001G011082E0AtanValue.hi = N3.frac (842886422211) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1685772844420 : Int) * 274877906944 = (421443211105 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G011082E0AtanPositive.lo) = q11EdgeS001G011082E0AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1685772844422 : Int) * 549755813888 = (842886422211 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G011082E0AtanPositive.hi) = q11EdgeS001G011082E0AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G011082E0 : EV := ⟨⟨((-43024300317 : Rat) / 274877906944), ((-172097200997 : Rat) / 1099511627776)⟩, ⟨((1928940449601 : Rat) / 2199023255552), ((964470224913 : Rat) / 1099511627776)⟩, ⟨((421443211105 : Rat) / 274877906944), ((842886422211 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS001G011082E0AtU_exact : edge q11EdgeS001G011082E0U q11EdgeS001G011082Y = q11EdgeS001G011082E0 := by
  refine q11Edge082_exact q11EdgeS001G011082E0U q11EdgeS001G011082Y q11EdgeS001G011082E0LogArgument q11EdgeS001G011082E0AtanArgument q11EdgeS001G011082E0LogValue q11EdgeS001G011082E0AtanValue q11EdgeS001G011082E0
    q11EdgeS001G011082E0LogArgument_exact q11EdgeS001G011082E0AtanArgument_exact q11EdgeS001G011082E0LogValue_exact q11EdgeS001G011082E0AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G011082E0U = N3.frac (12030827032068942204529) (5007809373708773605000) := rfl
  have hBridge5 : q11EdgeS001G011082Y = N3.frac (90502084690000000) (1001561874741754721) := rfl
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
  have hInt17 : 0 < (5007809373708773605000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5007809373708773604999 rfl
  have hInt18 : (0 : Int) * 5007809373708773605000 ≤ (12030827032068942204529 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12030827032068942204529 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G011082E0U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1001561874741754721 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1001561874741754720 rfl
  have hInt22 : (0 : Int) * 1001561874741754721 ≤ (90502084690000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 90502084690000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G011082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G011082E0LogValue.lo = N3.frac (1928940449601) (1099511627776) := rfl
  have hBridge25 : q11EdgeS001G011082E0LogValue.hi = N3.frac (964470224913) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1928940449601 : Int) * (2199023255552 : Int) = (1928940449601 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G011082E0LogValue.lo) = N3.frac (1928940449601) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (964470224913 : Int) * (1099511627776 : Int) = (964470224913 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G011082E0LogValue.hi) = N3.frac (964470224913) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G011082E0AtanValue.lo = N3.frac (421443211105) (274877906944) := rfl
  have hBridge37 : q11EdgeS001G011082E0AtanValue.hi = N3.frac (842886422211) (549755813888) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1928940449601 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-270082805951 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G011082E0LogValue.lo) - (1 : Rat)) = N3.frac (-270082805951) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5007809373708773605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (268592421272119256810059202560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (12030827032068942204529 : Int) * (-270082805951 : Int) * (268592421272119256810059202560000 : Int) = (-79251695676398082231210733179319 : Int) * 5007809373708773605000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS001G011082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G011082E0LogValue.lo) - (1 : Rat))) = N3.frac (-79251695676398082231210733179319) (268592421272119256810059202560000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1001561874741754721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (2150837748468142486174302208 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (90502084690000000 : Int) * (421443211105 : Int) * (2150837748468142486174302208 : Int) = (297980384245705144394140625 : Int) * 1001561874741754721 * 274877906944 := rfl
  have hBridge52 : (q11EdgeS001G011082Y * q11EdgeS001G011082E0AtanValue.lo) = N3.frac (297980384245705144394140625) (2150837748468142486174302208) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (268592421272119256810059202560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2150837748468142486174302208 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (11012289272156889529212427304960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-79251695676398082231210733179319 : Int) * 2150837748468142486174302208 + (297980384245705144394140625 : Int) * 268592421272119256810059202560000) * (11012289272156889529212427304960000 : Int) = (-1723659955394311032181640060352079 : Int) * 268592421272119256810059202560000 * 2150837748468142486174302208 := rfl
  have hBridge57 : ((q11EdgeS001G011082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G011082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS001G011082Y * q11EdgeS001G011082E0AtanValue.lo)) = N3.frac (-1723659955394311032181640060352079) (11012289272156889529212427304960000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((964470224913 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-135041402863 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G011082E0LogValue.hi) - (1 : Rat)) = N3.frac (-135041402863) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5007809373708773605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (5506144636078444764606213652480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (12030827032068942204529 : Int) * (-135041402863 : Int) * (5506144636078444764606213652480000 : Int) = (-1624659760012692644632064032166527 : Int) * 5007809373708773605000 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS001G011082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G011082E0LogValue.hi) - (1 : Rat))) = N3.frac (-1624659760012692644632064032166527) (5506144636078444764606213652480000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1001561874741754721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (4301675496936284972348604416 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (90502084690000000 : Int) * (842886422211 : Int) * (4301675496936284972348604416 : Int) = (595960768492117336324921875 : Int) * 1001561874741754721 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS001G011082Y * q11EdgeS001G011082E0AtanValue.hi) = N3.frac (595960768492117336324921875) (4301675496936284972348604416) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (5506144636078444764606213652480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (4301675496936284972348604416 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (5506144636078444764606213652480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-1624659760012692644632064032166527 : Int) * 4301675496936284972348604416 + (595960768492117336324921875 : Int) * 5506144636078444764606213652480000) * (5506144636078444764606213652480000 : Int) = (-861829976342782454136164032166527 : Int) * 5506144636078444764606213652480000 * 4301675496936284972348604416 := rfl
  have hBridge77 : ((q11EdgeS001G011082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G011082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS001G011082Y * q11EdgeS001G011082E0AtanValue.hi)) = N3.frac (-861829976342782454136164032166527) (5506144636078444764606213652480000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (11012289272156889529212427304960000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-172097201268 : Int) * 11012289272156889529212427304960000 ≤ (-1723659955394311032181640060352079 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3914970857643084169474673733533696 rfl
  have hInt80 : (-1723659955394311032181640060352079 : Int) * 1099511627776 < ((-172097201268 : Int)+1) * 11012289272156889529212427304960000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7097318414513805359737753571426303 rfl
  have hBridge81 : (rdn ((q11EdgeS001G011082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G011082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS001G011082Y * q11EdgeS001G011082E0AtanValue.lo))) = N3.frac (-172097201268) 1099511627776 := root129_rdn_cert (-172097201268 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (5506144636078444764606213652480000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-172097200997 : Int)-1) * 5506144636078444764606213652480000 < (-861829976342782454136164032166527 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4447363653370568314620555504386047 rfl
  have hInt84 : (-861829976342782454136164032166527 : Int) * 1099511627776 ≤ (-172097200997 : Int) * 5506144636078444764606213652480000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1058780982707876449985658148093952 rfl
  have hBridge85 : (rup ((q11EdgeS001G011082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G011082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS001G011082Y * q11EdgeS001G011082E0AtanValue.hi))) = N3.frac (-172097200997) 1099511627776 := root129_rup_cert (-172097200997 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G011082E0.g.lo = N3.frac (-43024300317) (274877906944) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-172097201268 : Int) * 274877906944 = (-43024300317 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G011082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G011082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS001G011082Y * q11EdgeS001G011082E0AtanValue.lo))) = q11EdgeS001G011082E0.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G011082E0.g.hi = N3.frac (-172097200997) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-172097200997 : Int) * 1099511627776 = (-172097200997 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G011082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G011082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS001G011082Y * q11EdgeS001G011082E0AtanValue.hi))) = q11EdgeS001G011082E0.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G011082E0.l.lo = N3.frac (1928940449601) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1928940449601 : Int) * 2199023255552 = (1928940449601 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G011082E0LogValue.lo) = q11EdgeS001G011082E0.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G011082E0.l.hi = N3.frac (964470224913) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (964470224913 : Int) * 1099511627776 = (964470224913 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G011082E0LogValue.hi) = q11EdgeS001G011082E0.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G011082E0.a.lo = N3.frac (421443211105) (274877906944) := rfl
  have hInt107 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (421443211105 : Int) * 274877906944 = (421443211105 : Int) * 274877906944 := rfl
  have hBridge110 : q11EdgeS001G011082E0AtanValue.lo = q11EdgeS001G011082E0.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G011082E0.a.hi = N3.frac (842886422211) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (842886422211 : Int) * 549755813888 = (842886422211 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS001G011082E0AtanValue.hi = q11EdgeS001G011082E0.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G011082E0_exact : edge (q11EdgeS001G011082X) q11EdgeS001G011082Y = q11EdgeS001G011082E0 := by
  rw [q11EdgeS001G011082E0U_exact]
  exact q11EdgeS001G011082E0AtU_exact

end Li2Lean.P0.Q11Data
end
