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
def q11EdgeS002G027082E0U : Rat := ((12026871290021308214489 : Rat) / 5034145872028573805000)
def q11EdgeS002G027082E0LogArgument : Rat := ((145540954864264025860160786281624709229531121 : Rat) / 25342624660862329788976982382332178025000000)
def q11EdgeS002G027082E0AtanArgument : Rat := ((12026871290021308214489 : Rat) / 946214477550000000000)
theorem q11EdgeS002G027082E0U_exact : q11EdgeS002G027082X = q11EdgeS002G027082E0U := by
  have hBridge1 : q11EdgeS002G027082X = N3.frac (12026871290021308214489) (5034145872028573805000) := rfl
  have hBridge2 : q11EdgeS002G027082E0U = N3.frac (12026871290021308214489) (5034145872028573805000) := rfl
  have hInt3 : (5034145872028573805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5034145872028573805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (12026871290021308214489 : Int) * 5034145872028573805000 = (12026871290021308214489 : Int) * 5034145872028573805000 := rfl
  have hBridge6 : q11EdgeS002G027082X = q11EdgeS002G027082E0U := by simpa only [hBridge1, hBridge2] using N3.eq hInt3 hInt4 hInt5
  exact hBridge6
theorem q11EdgeS002G027082E0LogArgument_exact : q11EdgeS002G027082E0U ^ 2 + q11EdgeS002G027082Y ^ 2 = q11EdgeS002G027082E0LogArgument := by
  have hBridge1 : q11EdgeS002G027082E0U = N3.frac (12026871290021308214489) (5034145872028573805000) := rfl
  have hInt2 : (5034145872028573805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5034145872028573805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25342624660862329788976982382332178025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (12026871290021308214489 : Int) * (12026871290021308214489 : Int) * (25342624660862329788976982382332178025000000 : Int) = (144645633026738806406158286281624709229531121 : Int) * 5034145872028573805000 * 5034145872028573805000 := rfl
  have hBridge6 : (q11EdgeS002G027082E0U * q11EdgeS002G027082E0U) = N3.frac (144645633026738806406158286281624709229531121) (25342624660862329788976982382332178025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G027082E0U ^ 2) = (q11EdgeS002G027082E0U * q11EdgeS002G027082E0U) := pow_two q11EdgeS002G027082E0U
  have hBridge8 : (q11EdgeS002G027082E0U ^ 2) = N3.frac (144645633026738806406158286281624709229531121) (25342624660862329788976982382332178025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((144645633026738806406158286281624709229531121 : Int) * 1013704986434493191559079295293287121 + (35812873501008778160100000000000000 : Int) * 25342624660862329788976982382332178025000000) * (25342624660862329788976982382332178025000000 : Int) = (145540954864264025860160786281624709229531121 : Int) * 25342624660862329788976982382332178025000000 * 1013704986434493191559079295293287121 := rfl
  have hBridge21 : ((q11EdgeS002G027082E0U ^ 2) + (q11EdgeS002G027082Y ^ 2)) = N3.frac (145540954864264025860160786281624709229531121) (25342624660862329788976982382332178025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G027082E0LogArgument = N3.frac (145540954864264025860160786281624709229531121) (25342624660862329788976982382332178025000000) := rfl
  have hInt23 : (25342624660862329788976982382332178025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25342624660862329788976982382332178025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (145540954864264025860160786281624709229531121 : Int) * 25342624660862329788976982382332178025000000 = (145540954864264025860160786281624709229531121 : Int) * 25342624660862329788976982382332178025000000 := rfl
  have hBridge26 : ((q11EdgeS002G027082E0U ^ 2) + (q11EdgeS002G027082Y ^ 2)) = q11EdgeS002G027082E0LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G027082E0AtanArgument_exact : q11EdgeS002G027082E0U / q11EdgeS002G027082Y = q11EdgeS002G027082E0AtanArgument := by
  have hBridge1 : q11EdgeS002G027082E0U = N3.frac (12026871290021308214489) (5034145872028573805000) := rfl
  have hBridge2 : q11EdgeS002G027082Y = N3.frac (189242895510000000) (1006829174405714761) := rfl
  have hInt3 : (5034145872028573805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1006829174405714761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (946214477550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (189242895510000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (12026871290021308214489 : Int) * 1006829174405714761 * (946214477550000000000 : Int) = (12026871290021308214489 : Int) * 5034145872028573805000 * (189242895510000000 : Int) := rfl
  have hBridge8 : (q11EdgeS002G027082E0U / q11EdgeS002G027082Y) = N3.frac (12026871290021308214489) (946214477550000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G027082E0AtanArgument = N3.frac (12026871290021308214489) (946214477550000000000) := rfl
  have hInt10 : (946214477550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (946214477550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (12026871290021308214489 : Int) * 946214477550000000000 = (12026871290021308214489 : Int) * 946214477550000000000 := rfl
  have hBridge13 : (q11EdgeS002G027082E0U / q11EdgeS002G027082Y) = q11EdgeS002G027082E0AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G027082E0LogK : Int := 3
def q11EdgeS002G027082E0LogDown : Rat := ((789302481157 : Rat) / 1099511627776)
def q11EdgeS002G027082E0LogUp : Rat := ((394651240579 : Rat) / 549755813888)
def q11EdgeS002G027082E0LogY : Rat := ((-310209146619 : Rat) / 1888814108933)
theorem q11EdgeS002G027082E0LogK_exact : logRed q11EdgeS002G027082E0LogArgument = q11EdgeS002G027082E0LogK := by
  have hBridge1 : q11EdgeS002G027082E0LogArgument = N3.frac (145540954864264025860160786281624709229531121) (25342624660862329788976982382332178025000000) := rfl
  have hInt2 : (25342624660862329788976982382332178025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-10959112374459188343822232371880261431844719 : Int) * 145540954864264025860160786281624709229531121 + (62937430545889214342654499454412249232118018 : Int) * 25342624660862329788976982382332178025000000 = 1 := rfl
  have hBridge4 : q11EdgeS002G027082E0LogArgument.num = (145540954864264025860160786281624709229531121 : Int) ∧ q11EdgeS002G027082E0LogArgument.den = (25342624660862329788976982382332178025000000 : Nat) := N3.canonical hInt2 (-10959112374459188343822232371880261431844719) (62937430545889214342654499454412249232118018) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 146 ≤ 145540954864264025860160786281624709229531121 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (145540954864264025860160786281624709229531121 : Nat) < 2 ^ (146 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 145540954864264025860160786281624709229531121 = 146 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 25342624660862329788976982382332178025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (25342624660862329788976982382332178025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 25342624660862329788976982382332178025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (25342624660862329788976982382332178025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (101370498643449319155907929529328712100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (145540954864264025860160786281624709229531121 : Int) * 1 * (101370498643449319155907929529328712100000000 : Int) = (145540954864264025860160786281624709229531121 : Int) * 25342624660862329788976982382332178025000000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS002G027082E0LogArgument / pow2z (2 : Int)) = N3.frac (145540954864264025860160786281624709229531121) (101370498643449319155907929529328712100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (101370498643449319155907929529328712100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 101370498643449319155907929529328712099999999 rfl
  have hInt41 : (4 : Int) * 101370498643449319155907929529328712100000000 < (145540954864264025860160786281624709229531121 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 31140870018994800956850640727559279288593362 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS002G027082E0LogArgument / pow2z (2 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (146 : Int) - 144 = 2 := rfl
  have he : (Nat.log2 q11EdgeS002G027082E0LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G027082E0LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 145540954864264025860160786281624709229531121 : Int) - (Nat.log2 25342624660862329788976982382332178025000000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS002G027082E0LogArgument (2) he hBridge42
theorem q11EdgeS002G027082E0LogDown_exact : rdn (q11EdgeS002G027082E0LogArgument / pow2z q11EdgeS002G027082E0LogK) = q11EdgeS002G027082E0LogDown := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G027082E0LogK = pow2z (3 : Int) := by simp only [q11EdgeS002G027082E0LogK]
  have hBridge8 : pow2z q11EdgeS002G027082E0LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G027082E0LogArgument = N3.frac (145540954864264025860160786281624709229531121) (25342624660862329788976982382332178025000000) := rfl
  have hInt10 : (25342624660862329788976982382332178025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (202740997286898638311815859058657424200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (145540954864264025860160786281624709229531121 : Int) * 1 * (202740997286898638311815859058657424200000000 : Int) = (145540954864264025860160786281624709229531121 : Int) * 25342624660862329788976982382332178025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS002G027082E0LogArgument / pow2z q11EdgeS002G027082E0LogK) = N3.frac (145540954864264025860160786281624709229531121) (202740997286898638311815859058657424200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (202740997286898638311815859058657424200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (789302481157 : Int) * 202740997286898638311815859058657424200000000 ≤ (145540954864264025860160786281624709229531121 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 86583616663349288493515080565797860560016896 rfl
  have hInt18 : (145540954864264025860160786281624709229531121 : Int) * 1099511627776 < ((789302481157 : Int)+1) * 202740997286898638311815859058657424200000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 116157380623549349818300778492859563639983103 rfl
  have hBridge19 : (rdn (q11EdgeS002G027082E0LogArgument / pow2z q11EdgeS002G027082E0LogK)) = N3.frac (789302481157) 1099511627776 := root129_rdn_cert (789302481157 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G027082E0LogDown = N3.frac (789302481157) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (789302481157 : Int) * 1099511627776 = (789302481157 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS002G027082E0LogArgument / pow2z q11EdgeS002G027082E0LogK)) = q11EdgeS002G027082E0LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G027082E0LogUp_exact : rup (q11EdgeS002G027082E0LogArgument / pow2z q11EdgeS002G027082E0LogK) = q11EdgeS002G027082E0LogUp := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G027082E0LogK = pow2z (3 : Int) := by simp only [q11EdgeS002G027082E0LogK]
  have hBridge8 : pow2z q11EdgeS002G027082E0LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G027082E0LogArgument = N3.frac (145540954864264025860160786281624709229531121) (25342624660862329788976982382332178025000000) := rfl
  have hInt10 : (25342624660862329788976982382332178025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (202740997286898638311815859058657424200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (145540954864264025860160786281624709229531121 : Int) * 1 * (202740997286898638311815859058657424200000000 : Int) = (145540954864264025860160786281624709229531121 : Int) * 25342624660862329788976982382332178025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS002G027082E0LogArgument / pow2z q11EdgeS002G027082E0LogK) = N3.frac (145540954864264025860160786281624709229531121) (202740997286898638311815859058657424200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (202740997286898638311815859058657424200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((789302481158 : Int)-1) * 202740997286898638311815859058657424200000000 < (145540954864264025860160786281624709229531121 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 86583616663349288493515080565797860560016895 rfl
  have hInt18 : (145540954864264025860160786281624709229531121 : Int) * 1099511627776 ≤ (789302481158 : Int) * 202740997286898638311815859058657424200000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 116157380623549349818300778492859563639983104 rfl
  have hBridge19 : (rup (q11EdgeS002G027082E0LogArgument / pow2z q11EdgeS002G027082E0LogK)) = N3.frac (789302481158) 1099511627776 := root129_rup_cert (789302481158 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G027082E0LogUp = N3.frac (394651240579) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (789302481158 : Int) * 549755813888 = (394651240579 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS002G027082E0LogArgument / pow2z q11EdgeS002G027082E0LogK)) = q11EdgeS002G027082E0LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G027082E0LogY_exact : logCoordinate q11EdgeS002G027082E0LogDown = q11EdgeS002G027082E0LogY := by
  have hBridge1 : q11EdgeS002G027082E0LogDown = N3.frac (789302481157) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((789302481157 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-310209146619 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS002G027082E0LogDown - (1 : Rat)) = N3.frac (-310209146619) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((789302481157 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1888814108933 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS002G027082E0LogDown + (1 : Rat)) = N3.frac (1888814108933) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1888814108933 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1888814108933 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-310209146619 : Int) * 1099511627776 * (1888814108933 : Int) = (-310209146619 : Int) * 1099511627776 * (1888814108933 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G027082E0LogDown - (1 : Rat)) / (q11EdgeS002G027082E0LogDown + (1 : Rat))) = N3.frac (-310209146619) (1888814108933) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G027082E0LogDown = ((q11EdgeS002G027082E0LogDown - (1 : Rat)) / (q11EdgeS002G027082E0LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G027082E0LogDown = N3.frac (-310209146619) (1888814108933) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G027082E0LogY = N3.frac (-310209146619) (1888814108933) := rfl
  have hInt23 : (1888814108933 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1888814108933 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-310209146619 : Int) * 1888814108933 = (-310209146619 : Int) * 1888814108933 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G027082E0LogDown = q11EdgeS002G027082E0LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G027082E0LogH0 : Rat := ((224545355007918894781342372675564959819104041469827034430000303319992930212416995214293061567616262859828879004144223152833708 : Rat) / 222511730326397063742932663309647770479054701798629687042281531165379320500451699746609017703322979730521057047464140944607865)
def q11EdgeS002G027082E0LogH1 : Rat := ((63399066151273213832819090049128647781263101480388325381240150301674632910815517138645382897871452289 : Rat) / 187109453106495015441492768652854281574149159886954829957136742189530132308705113260524021081445240355)
def q11EdgeS002G027082E0LogH2 : Rat := ((3565248194190185033371186639333940444094034344728607910456527211771938613088 : Rat) / 17482198149711734742537120911844058370147358277174464895296147235740180605065)
def q11EdgeS002G027082E0LogH3 : Rat := ((143008974932329115919139368525016231825676365171015 : Rat) / 980048566456449177161483492451701266981170838200317)
def q11EdgeS002G027082E0LogH4 : Rat := ((40109873550962784846563828 : Rat) / 353194255072331916249450411)
def q11EdgeS002G027082E0LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G027082E0LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G027082E0LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G027082E0LogP1 : Rat := ((96229714646088239131161 : Rat) / 3567618738104362790398489)
def q11EdgeS002G027082E0LogP2 : Rat := ((9260157980867569358140475779512280048161207921 : Rat) / 12727903460473365937162123278593522947807413483121)
def q11EdgeS002G027082E0LogP3 : Rat := ((891102360076582835144116715826305344112763503040284771188613311126281 : Rat) / 45408306882368142188408106264530021740642489031621986741028953859065404169)
def q11EdgeS002G027082E0LogP4 : Rat := ((85750525830625339030728686092478998319661357865803158351978606684310940425041708409793142241 : Rat) / 161999526499129883499127938227579464566362908993034484811373802761497950050826937887899585351900641)
def q11EdgeS002G027082E0LogP5 : Rat := ((8251748631433095054559920955887145336190445409687491986978276914654338295116752497315805022136386215501081928471801 : Rat) / 577952546302330035695928995609474728517025199476960226083848132897089144157017401939244201826812934364989758564841924531449)
def q11EdgeS002G027082E0LogP6 : Rat := ((794063416134055890270691621815251042797496616798301896094911560283416382545765190630708270475377182431103570972808945467321276068728890961 : Rat) / 2061914333923321988859028233303377707012939636306144389267195922697485024968316061943491842106108298336638371214208106893803025745178754047322580561)
theorem q11EdgeS002G027082E0LogH6_exact : hsum (q11EdgeS002G027082E0LogY ^ 2) 6 0 = q11EdgeS002G027082E0LogH6 := by
  have hBridge1 : q11EdgeS002G027082E0LogY = N3.frac (-310209146619) (1888814108933) := rfl
  have hInt2 : (1888814108933 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1888814108933 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3567618738104362790398489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-310209146619 : Int) * (-310209146619 : Int) * (3567618738104362790398489 : Int) = (96229714646088239131161 : Int) * 1888814108933 * 1888814108933 := rfl
  have hBridge6 : (q11EdgeS002G027082E0LogY * q11EdgeS002G027082E0LogY) = N3.frac (96229714646088239131161) (3567618738104362790398489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G027082E0LogY ^ 2) = (q11EdgeS002G027082E0LogY * q11EdgeS002G027082E0LogY) := pow_two q11EdgeS002G027082E0LogY
  have hBridge8 : (q11EdgeS002G027082E0LogY ^ 2) = N3.frac (96229714646088239131161) (3567618738104362790398489) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G027082E0LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G027082E0LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G027082E0LogH5_exact : hsum (q11EdgeS002G027082E0LogY ^ 2) 5 1 = q11EdgeS002G027082E0LogH5 := by
  have hBridge1 : q11EdgeS002G027082E0LogY = N3.frac (-310209146619) (1888814108933) := rfl
  have hInt2 : (1888814108933 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1888814108933 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3567618738104362790398489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-310209146619 : Int) * (-310209146619 : Int) * (3567618738104362790398489 : Int) = (96229714646088239131161 : Int) * 1888814108933 * 1888814108933 := rfl
  have hBridge6 : (q11EdgeS002G027082E0LogY * q11EdgeS002G027082E0LogY) = N3.frac (96229714646088239131161) (3567618738104362790398489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G027082E0LogY ^ 2) = (q11EdgeS002G027082E0LogY * q11EdgeS002G027082E0LogY) := pow_two q11EdgeS002G027082E0LogY
  have hBridge8 : (q11EdgeS002G027082E0LogY ^ 2) = N3.frac (96229714646088239131161) (3567618738104362790398489) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G027082E0LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G027082E0LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3567618738104362790398489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (96229714646088239131161 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3567618738104362790398489 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G027082E0LogY ^ 2) * q11EdgeS002G027082E0LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G027082E0LogY ^ 2) * q11EdgeS002G027082E0LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G027082E0LogY ^ 2) * q11EdgeS002G027082E0LogH6)) = q11EdgeS002G027082E0LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G027082E0LogY ^ 2) 5 0 q11EdgeS002G027082E0LogH6 q11EdgeS002G027082E0LogH5 q11EdgeS002G027082E0LogH6_exact hBridge32
theorem q11EdgeS002G027082E0LogH4_exact : hsum (q11EdgeS002G027082E0LogY ^ 2) 4 2 = q11EdgeS002G027082E0LogH4 := by
  have hBridge1 : q11EdgeS002G027082E0LogY = N3.frac (-310209146619) (1888814108933) := rfl
  have hInt2 : (1888814108933 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1888814108933 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3567618738104362790398489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-310209146619 : Int) * (-310209146619 : Int) * (3567618738104362790398489 : Int) = (96229714646088239131161 : Int) * 1888814108933 * 1888814108933 := rfl
  have hBridge6 : (q11EdgeS002G027082E0LogY * q11EdgeS002G027082E0LogY) = N3.frac (96229714646088239131161) (3567618738104362790398489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G027082E0LogY ^ 2) = (q11EdgeS002G027082E0LogY * q11EdgeS002G027082E0LogY) := pow_two q11EdgeS002G027082E0LogY
  have hBridge8 : (q11EdgeS002G027082E0LogY ^ 2) = N3.frac (96229714646088239131161) (3567618738104362790398489) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G027082E0LogH4 = N3.frac (40109873550962784846563828) (353194255072331916249450411) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G027082E0LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3567618738104362790398489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (39243806119147990694383379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (96229714646088239131161 : Int) * (1 : Int) * (39243806119147990694383379 : Int) = (96229714646088239131161 : Int) * 3567618738104362790398489 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G027082E0LogY ^ 2) * q11EdgeS002G027082E0LogH5) = N3.frac (96229714646088239131161) (39243806119147990694383379) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (39243806119147990694383379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (353194255072331916249450411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 39243806119147990694383379 + (96229714646088239131161 : Int) * 9) * (353194255072331916249450411 : Int) = (40109873550962784846563828 : Int) * 9 * 39243806119147990694383379 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G027082E0LogY ^ 2) * q11EdgeS002G027082E0LogH5)) = N3.frac (40109873550962784846563828) (353194255072331916249450411) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (353194255072331916249450411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (353194255072331916249450411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (40109873550962784846563828 : Int) * 353194255072331916249450411 = (40109873550962784846563828 : Int) * 353194255072331916249450411 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G027082E0LogY ^ 2) * q11EdgeS002G027082E0LogH5)) = q11EdgeS002G027082E0LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G027082E0LogY ^ 2) 4 1 q11EdgeS002G027082E0LogH5 q11EdgeS002G027082E0LogH4 q11EdgeS002G027082E0LogH5_exact hBridge32
theorem q11EdgeS002G027082E0LogH3_exact : hsum (q11EdgeS002G027082E0LogY ^ 2) 3 3 = q11EdgeS002G027082E0LogH3 := by
  have hBridge1 : q11EdgeS002G027082E0LogY = N3.frac (-310209146619) (1888814108933) := rfl
  have hInt2 : (1888814108933 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1888814108933 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3567618738104362790398489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-310209146619 : Int) * (-310209146619 : Int) * (3567618738104362790398489 : Int) = (96229714646088239131161 : Int) * 1888814108933 * 1888814108933 := rfl
  have hBridge6 : (q11EdgeS002G027082E0LogY * q11EdgeS002G027082E0LogY) = N3.frac (96229714646088239131161) (3567618738104362790398489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G027082E0LogY ^ 2) = (q11EdgeS002G027082E0LogY * q11EdgeS002G027082E0LogY) := pow_two q11EdgeS002G027082E0LogY
  have hBridge8 : (q11EdgeS002G027082E0LogY ^ 2) = N3.frac (96229714646088239131161) (3567618738104362790398489) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G027082E0LogH3 = N3.frac (143008974932329115919139368525016231825676365171015) (980048566456449177161483492451701266981170838200317) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G027082E0LogH4 = N3.frac (40109873550962784846563828) (353194255072331916249450411) := rfl
  have hInt19 : (3567618738104362790398489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (353194255072331916249450411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (140006938065207025308783356064528752425881548314331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (96229714646088239131161 : Int) * (40109873550962784846563828 : Int) * (140006938065207025308783356064528752425881548314331 : Int) = (428862409588870087193716065783925628542116693812 : Int) * 3567618738104362790398489 * 353194255072331916249450411 := rfl
  have hBridge23 : ((q11EdgeS002G027082E0LogY ^ 2) * q11EdgeS002G027082E0LogH4) = N3.frac (428862409588870087193716065783925628542116693812) (140006938065207025308783356064528752425881548314331) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (140006938065207025308783356064528752425881548314331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (980048566456449177161483492451701266981170838200317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 140006938065207025308783356064528752425881548314331 + (428862409588870087193716065783925628542116693812 : Int) * 7) * (980048566456449177161483492451701266981170838200317 : Int) = (143008974932329115919139368525016231825676365171015 : Int) * 7 * 140006938065207025308783356064528752425881548314331 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G027082E0LogY ^ 2) * q11EdgeS002G027082E0LogH4)) = N3.frac (143008974932329115919139368525016231825676365171015) (980048566456449177161483492451701266981170838200317) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (980048566456449177161483492451701266981170838200317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (980048566456449177161483492451701266981170838200317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (143008974932329115919139368525016231825676365171015 : Int) * 980048566456449177161483492451701266981170838200317 = (143008974932329115919139368525016231825676365171015 : Int) * 980048566456449177161483492451701266981170838200317 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G027082E0LogY ^ 2) * q11EdgeS002G027082E0LogH4)) = q11EdgeS002G027082E0LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G027082E0LogY ^ 2) 3 2 q11EdgeS002G027082E0LogH4 q11EdgeS002G027082E0LogH3 q11EdgeS002G027082E0LogH4_exact hBridge32
theorem q11EdgeS002G027082E0LogH2_exact : hsum (q11EdgeS002G027082E0LogY ^ 2) 2 4 = q11EdgeS002G027082E0LogH2 := by
  have hBridge1 : q11EdgeS002G027082E0LogY = N3.frac (-310209146619) (1888814108933) := rfl
  have hInt2 : (1888814108933 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1888814108933 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3567618738104362790398489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-310209146619 : Int) * (-310209146619 : Int) * (3567618738104362790398489 : Int) = (96229714646088239131161 : Int) * 1888814108933 * 1888814108933 := rfl
  have hBridge6 : (q11EdgeS002G027082E0LogY * q11EdgeS002G027082E0LogY) = N3.frac (96229714646088239131161) (3567618738104362790398489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G027082E0LogY ^ 2) = (q11EdgeS002G027082E0LogY * q11EdgeS002G027082E0LogY) := pow_two q11EdgeS002G027082E0LogY
  have hBridge8 : (q11EdgeS002G027082E0LogY ^ 2) = N3.frac (96229714646088239131161) (3567618738104362790398489) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G027082E0LogH2 = N3.frac (3565248194190185033371186639333940444094034344728607910456527211771938613088) (17482198149711734742537120911844058370147358277174464895296147235740180605065) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G027082E0LogH3 = N3.frac (143008974932329115919139368525016231825676365171015) (980048566456449177161483492451701266981170838200317) := rfl
  have hInt19 : (3567618738104362790398489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (980048566456449177161483492451701266981170838200317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3496439629942346948507424182368811674029471655434892979059229447148036121013 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (96229714646088239131161 : Int) * (143008974932329115919139368525016231825676365171015 : Int) * (3496439629942346948507424182368811674029471655434892979059229447148036121013 : Int) = (13761712849567616972752491393025754012912537858742986279459552924780498415 : Int) * 3567618738104362790398489 * 980048566456449177161483492451701266981170838200317 := rfl
  have hBridge23 : ((q11EdgeS002G027082E0LogY ^ 2) * q11EdgeS002G027082E0LogH3) = N3.frac (13761712849567616972752491393025754012912537858742986279459552924780498415) (3496439629942346948507424182368811674029471655434892979059229447148036121013) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3496439629942346948507424182368811674029471655434892979059229447148036121013 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (17482198149711734742537120911844058370147358277174464895296147235740180605065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3496439629942346948507424182368811674029471655434892979059229447148036121013 + (13761712849567616972752491393025754012912537858742986279459552924780498415 : Int) * 5) * (17482198149711734742537120911844058370147358277174464895296147235740180605065 : Int) = (3565248194190185033371186639333940444094034344728607910456527211771938613088 : Int) * 5 * 3496439629942346948507424182368811674029471655434892979059229447148036121013 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G027082E0LogY ^ 2) * q11EdgeS002G027082E0LogH3)) = N3.frac (3565248194190185033371186639333940444094034344728607910456527211771938613088) (17482198149711734742537120911844058370147358277174464895296147235740180605065) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (17482198149711734742537120911844058370147358277174464895296147235740180605065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (17482198149711734742537120911844058370147358277174464895296147235740180605065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3565248194190185033371186639333940444094034344728607910456527211771938613088 : Int) * 17482198149711734742537120911844058370147358277174464895296147235740180605065 = (3565248194190185033371186639333940444094034344728607910456527211771938613088 : Int) * 17482198149711734742537120911844058370147358277174464895296147235740180605065 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G027082E0LogY ^ 2) * q11EdgeS002G027082E0LogH3)) = q11EdgeS002G027082E0LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G027082E0LogY ^ 2) 2 3 q11EdgeS002G027082E0LogH3 q11EdgeS002G027082E0LogH2 q11EdgeS002G027082E0LogH3_exact hBridge32
theorem q11EdgeS002G027082E0LogH1_exact : hsum (q11EdgeS002G027082E0LogY ^ 2) 1 5 = q11EdgeS002G027082E0LogH1 := by
  have hBridge1 : q11EdgeS002G027082E0LogY = N3.frac (-310209146619) (1888814108933) := rfl
  have hInt2 : (1888814108933 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1888814108933 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3567618738104362790398489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-310209146619 : Int) * (-310209146619 : Int) * (3567618738104362790398489 : Int) = (96229714646088239131161 : Int) * 1888814108933 * 1888814108933 := rfl
  have hBridge6 : (q11EdgeS002G027082E0LogY * q11EdgeS002G027082E0LogY) = N3.frac (96229714646088239131161) (3567618738104362790398489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G027082E0LogY ^ 2) = (q11EdgeS002G027082E0LogY * q11EdgeS002G027082E0LogY) := pow_two q11EdgeS002G027082E0LogY
  have hBridge8 : (q11EdgeS002G027082E0LogY ^ 2) = N3.frac (96229714646088239131161) (3567618738104362790398489) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G027082E0LogH1 = N3.frac (63399066151273213832819090049128647781263101480388325381240150301674632910815517138645382897871452289) (187109453106495015441492768652854281574149159886954829957136742189530132308705113260524021081445240355) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G027082E0LogH2 = N3.frac (3565248194190185033371186639333940444094034344728607910456527211771938613088) (17482198149711734742537120911844058370147358277174464895296147235740180605065) := rfl
  have hInt19 : (3567618738104362790398489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (17482198149711734742537120911844058370147358277174464895296147235740180605065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (62369817702165005147164256217618093858049719962318276652378914063176710769568371086841340360481746785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (96229714646088239131161 : Int) * (3565248194190185033371186639333940444094034344728607910456527211771938613088 : Int) * (62369817702165005147164256217618093858049719962318276652378914063176710769568371086841340360481746785 : Int) = (343082816369402895218277943836851307737793839356682909620412079499307380415715350601347512463235168 : Int) * 3567618738104362790398489 * 17482198149711734742537120911844058370147358277174464895296147235740180605065 := rfl
  have hBridge23 : ((q11EdgeS002G027082E0LogY ^ 2) * q11EdgeS002G027082E0LogH2) = N3.frac (343082816369402895218277943836851307737793839356682909620412079499307380415715350601347512463235168) (62369817702165005147164256217618093858049719962318276652378914063176710769568371086841340360481746785) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (62369817702165005147164256217618093858049719962318276652378914063176710769568371086841340360481746785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (187109453106495015441492768652854281574149159886954829957136742189530132308705113260524021081445240355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 62369817702165005147164256217618093858049719962318276652378914063176710769568371086841340360481746785 + (343082816369402895218277943836851307737793839356682909620412079499307380415715350601347512463235168 : Int) * 3) * (187109453106495015441492768652854281574149159886954829957136742189530132308705113260524021081445240355 : Int) = (63399066151273213832819090049128647781263101480388325381240150301674632910815517138645382897871452289 : Int) * 3 * 62369817702165005147164256217618093858049719962318276652378914063176710769568371086841340360481746785 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G027082E0LogY ^ 2) * q11EdgeS002G027082E0LogH2)) = N3.frac (63399066151273213832819090049128647781263101480388325381240150301674632910815517138645382897871452289) (187109453106495015441492768652854281574149159886954829957136742189530132308705113260524021081445240355) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (187109453106495015441492768652854281574149159886954829957136742189530132308705113260524021081445240355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (187109453106495015441492768652854281574149159886954829957136742189530132308705113260524021081445240355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (63399066151273213832819090049128647781263101480388325381240150301674632910815517138645382897871452289 : Int) * 187109453106495015441492768652854281574149159886954829957136742189530132308705113260524021081445240355 = (63399066151273213832819090049128647781263101480388325381240150301674632910815517138645382897871452289 : Int) * 187109453106495015441492768652854281574149159886954829957136742189530132308705113260524021081445240355 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G027082E0LogY ^ 2) * q11EdgeS002G027082E0LogH2)) = q11EdgeS002G027082E0LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G027082E0LogY ^ 2) 1 4 q11EdgeS002G027082E0LogH2 q11EdgeS002G027082E0LogH1 q11EdgeS002G027082E0LogH2_exact hBridge32
theorem q11EdgeS002G027082E0LogH0_exact : hsum (q11EdgeS002G027082E0LogY ^ 2) 0 6 = q11EdgeS002G027082E0LogH0 := by
  have hBridge1 : q11EdgeS002G027082E0LogY = N3.frac (-310209146619) (1888814108933) := rfl
  have hInt2 : (1888814108933 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1888814108933 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3567618738104362790398489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-310209146619 : Int) * (-310209146619 : Int) * (3567618738104362790398489 : Int) = (96229714646088239131161 : Int) * 1888814108933 * 1888814108933 := rfl
  have hBridge6 : (q11EdgeS002G027082E0LogY * q11EdgeS002G027082E0LogY) = N3.frac (96229714646088239131161) (3567618738104362790398489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G027082E0LogY ^ 2) = (q11EdgeS002G027082E0LogY * q11EdgeS002G027082E0LogY) := pow_two q11EdgeS002G027082E0LogY
  have hBridge8 : (q11EdgeS002G027082E0LogY ^ 2) = N3.frac (96229714646088239131161) (3567618738104362790398489) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G027082E0LogH0 = N3.frac (224545355007918894781342372675564959819104041469827034430000303319992930212416995214293061567616262859828879004144223152833708) (222511730326397063742932663309647770479054701798629687042281531165379320500451699746609017703322979730521057047464140944607865) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G027082E0LogH1 = N3.frac (63399066151273213832819090049128647781263101480388325381240150301674632910815517138645382897871452289) (187109453106495015441492768652854281574149159886954829957136742189530132308705113260524021081445240355) := rfl
  have hInt19 : (3567618738104362790398489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (187109453106495015441492768652854281574149159886954829957136742189530132308705113260524021081445240355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (222511730326397063742932663309647770479054701798629687042281531165379320500451699746609017703322979730521057047464140944607865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (96229714646088239131161 : Int) * (63399066151273213832819090049128647781263101480388325381240150301674632910815517138645382897871452289 : Int) * (222511730326397063742932663309647770479054701798629687042281531165379320500451699746609017703322979730521057047464140944607865 : Int) = (2033624681521831038409709365917189340049339671197347387718772154613609711965295467684043864293283129307821956680082208225843 : Int) * 3567618738104362790398489 * 187109453106495015441492768652854281574149159886954829957136742189530132308705113260524021081445240355 := rfl
  have hBridge23 : ((q11EdgeS002G027082E0LogY ^ 2) * q11EdgeS002G027082E0LogH1) = N3.frac (2033624681521831038409709365917189340049339671197347387718772154613609711965295467684043864293283129307821956680082208225843) (222511730326397063742932663309647770479054701798629687042281531165379320500451699746609017703322979730521057047464140944607865) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (222511730326397063742932663309647770479054701798629687042281531165379320500451699746609017703322979730521057047464140944607865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (222511730326397063742932663309647770479054701798629687042281531165379320500451699746609017703322979730521057047464140944607865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 222511730326397063742932663309647770479054701798629687042281531165379320500451699746609017703322979730521057047464140944607865 + (2033624681521831038409709365917189340049339671197347387718772154613609711965295467684043864293283129307821956680082208225843 : Int) * 1) * (222511730326397063742932663309647770479054701798629687042281531165379320500451699746609017703322979730521057047464140944607865 : Int) = (224545355007918894781342372675564959819104041469827034430000303319992930212416995214293061567616262859828879004144223152833708 : Int) * 1 * 222511730326397063742932663309647770479054701798629687042281531165379320500451699746609017703322979730521057047464140944607865 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G027082E0LogY ^ 2) * q11EdgeS002G027082E0LogH1)) = N3.frac (224545355007918894781342372675564959819104041469827034430000303319992930212416995214293061567616262859828879004144223152833708) (222511730326397063742932663309647770479054701798629687042281531165379320500451699746609017703322979730521057047464140944607865) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (222511730326397063742932663309647770479054701798629687042281531165379320500451699746609017703322979730521057047464140944607865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (222511730326397063742932663309647770479054701798629687042281531165379320500451699746609017703322979730521057047464140944607865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (224545355007918894781342372675564959819104041469827034430000303319992930212416995214293061567616262859828879004144223152833708 : Int) * 222511730326397063742932663309647770479054701798629687042281531165379320500451699746609017703322979730521057047464140944607865 = (224545355007918894781342372675564959819104041469827034430000303319992930212416995214293061567616262859828879004144223152833708 : Int) * 222511730326397063742932663309647770479054701798629687042281531165379320500451699746609017703322979730521057047464140944607865 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G027082E0LogY ^ 2) * q11EdgeS002G027082E0LogH1)) = q11EdgeS002G027082E0LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G027082E0LogY ^ 2) 0 5 q11EdgeS002G027082E0LogH1 q11EdgeS002G027082E0LogH0 q11EdgeS002G027082E0LogH1_exact hBridge32
theorem q11EdgeS002G027082E0LogP0_exact : (q11EdgeS002G027082E0LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G027082E0LogP0 := by
  have hBridge1 : q11EdgeS002G027082E0LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G027082E0LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G027082E0LogP1_exact : (q11EdgeS002G027082E0LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G027082E0LogP1 := by
  have hBridge1 : q11EdgeS002G027082E0LogP1 = N3.frac (96229714646088239131161) (3567618738104362790398489) := rfl
  have hBridge2 : q11EdgeS002G027082E0LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G027082E0LogY = N3.frac (-310209146619) (1888814108933) := rfl
  have hInt4 : (1888814108933 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1888814108933 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3567618738104362790398489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-310209146619 : Int) * (-310209146619 : Int) * (3567618738104362790398489 : Int) = (96229714646088239131161 : Int) * 1888814108933 * 1888814108933 := rfl
  have hBridge8 : (q11EdgeS002G027082E0LogY * q11EdgeS002G027082E0LogY) = N3.frac (96229714646088239131161) (3567618738104362790398489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G027082E0LogY ^ 2) = (q11EdgeS002G027082E0LogY * q11EdgeS002G027082E0LogY) := pow_two q11EdgeS002G027082E0LogY
  have hBridge10 : (q11EdgeS002G027082E0LogY ^ 2) = N3.frac (96229714646088239131161) (3567618738104362790398489) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3567618738104362790398489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3567618738104362790398489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (96229714646088239131161 : Int) * (3567618738104362790398489 : Int) = (96229714646088239131161 : Int) * 1 * 3567618738104362790398489 := rfl
  have hBridge15 : (q11EdgeS002G027082E0LogP0 * (q11EdgeS002G027082E0LogY ^ 2)) = N3.frac (96229714646088239131161) (3567618738104362790398489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3567618738104362790398489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3567618738104362790398489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (96229714646088239131161 : Int) * 3567618738104362790398489 = (96229714646088239131161 : Int) * 3567618738104362790398489 := rfl
  have hBridge19 : (q11EdgeS002G027082E0LogP0 * (q11EdgeS002G027082E0LogY ^ 2)) = q11EdgeS002G027082E0LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G027082E0LogY ^ 2) 0 q11EdgeS002G027082E0LogP0 q11EdgeS002G027082E0LogP1 q11EdgeS002G027082E0LogP0_exact hBridge19
theorem q11EdgeS002G027082E0LogP2_exact : (q11EdgeS002G027082E0LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G027082E0LogP2 := by
  have hBridge1 : q11EdgeS002G027082E0LogP2 = N3.frac (9260157980867569358140475779512280048161207921) (12727903460473365937162123278593522947807413483121) := rfl
  have hBridge2 : q11EdgeS002G027082E0LogP1 = N3.frac (96229714646088239131161) (3567618738104362790398489) := rfl
  have hBridge3 : q11EdgeS002G027082E0LogY = N3.frac (-310209146619) (1888814108933) := rfl
  have hInt4 : (1888814108933 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1888814108933 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3567618738104362790398489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-310209146619 : Int) * (-310209146619 : Int) * (3567618738104362790398489 : Int) = (96229714646088239131161 : Int) * 1888814108933 * 1888814108933 := rfl
  have hBridge8 : (q11EdgeS002G027082E0LogY * q11EdgeS002G027082E0LogY) = N3.frac (96229714646088239131161) (3567618738104362790398489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G027082E0LogY ^ 2) = (q11EdgeS002G027082E0LogY * q11EdgeS002G027082E0LogY) := pow_two q11EdgeS002G027082E0LogY
  have hBridge10 : (q11EdgeS002G027082E0LogY ^ 2) = N3.frac (96229714646088239131161) (3567618738104362790398489) := hBridge9.trans hBridge8
  have hInt11 : (3567618738104362790398489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3567618738104362790398489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (12727903460473365937162123278593522947807413483121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (96229714646088239131161 : Int) * (96229714646088239131161 : Int) * (12727903460473365937162123278593522947807413483121 : Int) = (9260157980867569358140475779512280048161207921 : Int) * 3567618738104362790398489 * 3567618738104362790398489 := rfl
  have hBridge15 : (q11EdgeS002G027082E0LogP1 * (q11EdgeS002G027082E0LogY ^ 2)) = N3.frac (9260157980867569358140475779512280048161207921) (12727903460473365937162123278593522947807413483121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (12727903460473365937162123278593522947807413483121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (12727903460473365937162123278593522947807413483121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (9260157980867569358140475779512280048161207921 : Int) * 12727903460473365937162123278593522947807413483121 = (9260157980867569358140475779512280048161207921 : Int) * 12727903460473365937162123278593522947807413483121 := rfl
  have hBridge19 : (q11EdgeS002G027082E0LogP1 * (q11EdgeS002G027082E0LogY ^ 2)) = q11EdgeS002G027082E0LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G027082E0LogY ^ 2) 1 q11EdgeS002G027082E0LogP1 q11EdgeS002G027082E0LogP2 q11EdgeS002G027082E0LogP1_exact hBridge19
theorem q11EdgeS002G027082E0LogP3_exact : (q11EdgeS002G027082E0LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G027082E0LogP3 := by
  have hBridge1 : q11EdgeS002G027082E0LogP3 = N3.frac (891102360076582835144116715826305344112763503040284771188613311126281) (45408306882368142188408106264530021740642489031621986741028953859065404169) := rfl
  have hBridge2 : q11EdgeS002G027082E0LogP2 = N3.frac (9260157980867569358140475779512280048161207921) (12727903460473365937162123278593522947807413483121) := rfl
  have hBridge3 : q11EdgeS002G027082E0LogY = N3.frac (-310209146619) (1888814108933) := rfl
  have hInt4 : (1888814108933 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1888814108933 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3567618738104362790398489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-310209146619 : Int) * (-310209146619 : Int) * (3567618738104362790398489 : Int) = (96229714646088239131161 : Int) * 1888814108933 * 1888814108933 := rfl
  have hBridge8 : (q11EdgeS002G027082E0LogY * q11EdgeS002G027082E0LogY) = N3.frac (96229714646088239131161) (3567618738104362790398489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G027082E0LogY ^ 2) = (q11EdgeS002G027082E0LogY * q11EdgeS002G027082E0LogY) := pow_two q11EdgeS002G027082E0LogY
  have hBridge10 : (q11EdgeS002G027082E0LogY ^ 2) = N3.frac (96229714646088239131161) (3567618738104362790398489) := hBridge9.trans hBridge8
  have hInt11 : (12727903460473365937162123278593522947807413483121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3567618738104362790398489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (45408306882368142188408106264530021740642489031621986741028953859065404169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9260157980867569358140475779512280048161207921 : Int) * (96229714646088239131161 : Int) * (45408306882368142188408106264530021740642489031621986741028953859065404169 : Int) = (891102360076582835144116715826305344112763503040284771188613311126281 : Int) * 12727903460473365937162123278593522947807413483121 * 3567618738104362790398489 := rfl
  have hBridge15 : (q11EdgeS002G027082E0LogP2 * (q11EdgeS002G027082E0LogY ^ 2)) = N3.frac (891102360076582835144116715826305344112763503040284771188613311126281) (45408306882368142188408106264530021740642489031621986741028953859065404169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (45408306882368142188408106264530021740642489031621986741028953859065404169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (45408306882368142188408106264530021740642489031621986741028953859065404169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (891102360076582835144116715826305344112763503040284771188613311126281 : Int) * 45408306882368142188408106264530021740642489031621986741028953859065404169 = (891102360076582835144116715826305344112763503040284771188613311126281 : Int) * 45408306882368142188408106264530021740642489031621986741028953859065404169 := rfl
  have hBridge19 : (q11EdgeS002G027082E0LogP2 * (q11EdgeS002G027082E0LogY ^ 2)) = q11EdgeS002G027082E0LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G027082E0LogY ^ 2) 2 q11EdgeS002G027082E0LogP2 q11EdgeS002G027082E0LogP3 q11EdgeS002G027082E0LogP2_exact hBridge19
theorem q11EdgeS002G027082E0LogP4_exact : (q11EdgeS002G027082E0LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G027082E0LogP4 := by
  have hBridge1 : q11EdgeS002G027082E0LogP4 = N3.frac (85750525830625339030728686092478998319661357865803158351978606684310940425041708409793142241) (161999526499129883499127938227579464566362908993034484811373802761497950050826937887899585351900641) := rfl
  have hBridge2 : q11EdgeS002G027082E0LogP3 = N3.frac (891102360076582835144116715826305344112763503040284771188613311126281) (45408306882368142188408106264530021740642489031621986741028953859065404169) := rfl
  have hBridge3 : q11EdgeS002G027082E0LogY = N3.frac (-310209146619) (1888814108933) := rfl
  have hInt4 : (1888814108933 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1888814108933 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3567618738104362790398489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-310209146619 : Int) * (-310209146619 : Int) * (3567618738104362790398489 : Int) = (96229714646088239131161 : Int) * 1888814108933 * 1888814108933 := rfl
  have hBridge8 : (q11EdgeS002G027082E0LogY * q11EdgeS002G027082E0LogY) = N3.frac (96229714646088239131161) (3567618738104362790398489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G027082E0LogY ^ 2) = (q11EdgeS002G027082E0LogY * q11EdgeS002G027082E0LogY) := pow_two q11EdgeS002G027082E0LogY
  have hBridge10 : (q11EdgeS002G027082E0LogY ^ 2) = N3.frac (96229714646088239131161) (3567618738104362790398489) := hBridge9.trans hBridge8
  have hInt11 : (45408306882368142188408106264530021740642489031621986741028953859065404169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3567618738104362790398489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (161999526499129883499127938227579464566362908993034484811373802761497950050826937887899585351900641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (891102360076582835144116715826305344112763503040284771188613311126281 : Int) * (96229714646088239131161 : Int) * (161999526499129883499127938227579464566362908993034484811373802761497950050826937887899585351900641 : Int) = (85750525830625339030728686092478998319661357865803158351978606684310940425041708409793142241 : Int) * 45408306882368142188408106264530021740642489031621986741028953859065404169 * 3567618738104362790398489 := rfl
  have hBridge15 : (q11EdgeS002G027082E0LogP3 * (q11EdgeS002G027082E0LogY ^ 2)) = N3.frac (85750525830625339030728686092478998319661357865803158351978606684310940425041708409793142241) (161999526499129883499127938227579464566362908993034484811373802761497950050826937887899585351900641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (161999526499129883499127938227579464566362908993034484811373802761497950050826937887899585351900641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (161999526499129883499127938227579464566362908993034484811373802761497950050826937887899585351900641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (85750525830625339030728686092478998319661357865803158351978606684310940425041708409793142241 : Int) * 161999526499129883499127938227579464566362908993034484811373802761497950050826937887899585351900641 = (85750525830625339030728686092478998319661357865803158351978606684310940425041708409793142241 : Int) * 161999526499129883499127938227579464566362908993034484811373802761497950050826937887899585351900641 := rfl
  have hBridge19 : (q11EdgeS002G027082E0LogP3 * (q11EdgeS002G027082E0LogY ^ 2)) = q11EdgeS002G027082E0LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G027082E0LogY ^ 2) 3 q11EdgeS002G027082E0LogP3 q11EdgeS002G027082E0LogP4 q11EdgeS002G027082E0LogP3_exact hBridge19
theorem q11EdgeS002G027082E0LogP5_exact : (q11EdgeS002G027082E0LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G027082E0LogP5 := by
  have hBridge1 : q11EdgeS002G027082E0LogP5 = N3.frac (8251748631433095054559920955887145336190445409687491986978276914654338295116752497315805022136386215501081928471801) (577952546302330035695928995609474728517025199476960226083848132897089144157017401939244201826812934364989758564841924531449) := rfl
  have hBridge2 : q11EdgeS002G027082E0LogP4 = N3.frac (85750525830625339030728686092478998319661357865803158351978606684310940425041708409793142241) (161999526499129883499127938227579464566362908993034484811373802761497950050826937887899585351900641) := rfl
  have hBridge3 : q11EdgeS002G027082E0LogY = N3.frac (-310209146619) (1888814108933) := rfl
  have hInt4 : (1888814108933 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1888814108933 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3567618738104362790398489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-310209146619 : Int) * (-310209146619 : Int) * (3567618738104362790398489 : Int) = (96229714646088239131161 : Int) * 1888814108933 * 1888814108933 := rfl
  have hBridge8 : (q11EdgeS002G027082E0LogY * q11EdgeS002G027082E0LogY) = N3.frac (96229714646088239131161) (3567618738104362790398489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G027082E0LogY ^ 2) = (q11EdgeS002G027082E0LogY * q11EdgeS002G027082E0LogY) := pow_two q11EdgeS002G027082E0LogY
  have hBridge10 : (q11EdgeS002G027082E0LogY ^ 2) = N3.frac (96229714646088239131161) (3567618738104362790398489) := hBridge9.trans hBridge8
  have hInt11 : (161999526499129883499127938227579464566362908993034484811373802761497950050826937887899585351900641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3567618738104362790398489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (577952546302330035695928995609474728517025199476960226083848132897089144157017401939244201826812934364989758564841924531449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (85750525830625339030728686092478998319661357865803158351978606684310940425041708409793142241 : Int) * (96229714646088239131161 : Int) * (577952546302330035695928995609474728517025199476960226083848132897089144157017401939244201826812934364989758564841924531449 : Int) = (8251748631433095054559920955887145336190445409687491986978276914654338295116752497315805022136386215501081928471801 : Int) * 161999526499129883499127938227579464566362908993034484811373802761497950050826937887899585351900641 * 3567618738104362790398489 := rfl
  have hBridge15 : (q11EdgeS002G027082E0LogP4 * (q11EdgeS002G027082E0LogY ^ 2)) = N3.frac (8251748631433095054559920955887145336190445409687491986978276914654338295116752497315805022136386215501081928471801) (577952546302330035695928995609474728517025199476960226083848132897089144157017401939244201826812934364989758564841924531449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (577952546302330035695928995609474728517025199476960226083848132897089144157017401939244201826812934364989758564841924531449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (577952546302330035695928995609474728517025199476960226083848132897089144157017401939244201826812934364989758564841924531449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8251748631433095054559920955887145336190445409687491986978276914654338295116752497315805022136386215501081928471801 : Int) * 577952546302330035695928995609474728517025199476960226083848132897089144157017401939244201826812934364989758564841924531449 = (8251748631433095054559920955887145336190445409687491986978276914654338295116752497315805022136386215501081928471801 : Int) * 577952546302330035695928995609474728517025199476960226083848132897089144157017401939244201826812934364989758564841924531449 := rfl
  have hBridge19 : (q11EdgeS002G027082E0LogP4 * (q11EdgeS002G027082E0LogY ^ 2)) = q11EdgeS002G027082E0LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G027082E0LogY ^ 2) 4 q11EdgeS002G027082E0LogP4 q11EdgeS002G027082E0LogP5 q11EdgeS002G027082E0LogP4_exact hBridge19
theorem q11EdgeS002G027082E0LogP6_exact : (q11EdgeS002G027082E0LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G027082E0LogP6 := by
  have hBridge1 : q11EdgeS002G027082E0LogP6 = N3.frac (794063416134055890270691621815251042797496616798301896094911560283416382545765190630708270475377182431103570972808945467321276068728890961) (2061914333923321988859028233303377707012939636306144389267195922697485024968316061943491842106108298336638371214208106893803025745178754047322580561) := rfl
  have hBridge2 : q11EdgeS002G027082E0LogP5 = N3.frac (8251748631433095054559920955887145336190445409687491986978276914654338295116752497315805022136386215501081928471801) (577952546302330035695928995609474728517025199476960226083848132897089144157017401939244201826812934364989758564841924531449) := rfl
  have hBridge3 : q11EdgeS002G027082E0LogY = N3.frac (-310209146619) (1888814108933) := rfl
  have hInt4 : (1888814108933 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1888814108933 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3567618738104362790398489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-310209146619 : Int) * (-310209146619 : Int) * (3567618738104362790398489 : Int) = (96229714646088239131161 : Int) * 1888814108933 * 1888814108933 := rfl
  have hBridge8 : (q11EdgeS002G027082E0LogY * q11EdgeS002G027082E0LogY) = N3.frac (96229714646088239131161) (3567618738104362790398489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G027082E0LogY ^ 2) = (q11EdgeS002G027082E0LogY * q11EdgeS002G027082E0LogY) := pow_two q11EdgeS002G027082E0LogY
  have hBridge10 : (q11EdgeS002G027082E0LogY ^ 2) = N3.frac (96229714646088239131161) (3567618738104362790398489) := hBridge9.trans hBridge8
  have hInt11 : (577952546302330035695928995609474728517025199476960226083848132897089144157017401939244201826812934364989758564841924531449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3567618738104362790398489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2061914333923321988859028233303377707012939636306144389267195922697485024968316061943491842106108298336638371214208106893803025745178754047322580561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (8251748631433095054559920955887145336190445409687491986978276914654338295116752497315805022136386215501081928471801 : Int) * (96229714646088239131161 : Int) * (2061914333923321988859028233303377707012939636306144389267195922697485024968316061943491842106108298336638371214208106893803025745178754047322580561 : Int) = (794063416134055890270691621815251042797496616798301896094911560283416382545765190630708270475377182431103570972808945467321276068728890961 : Int) * 577952546302330035695928995609474728517025199476960226083848132897089144157017401939244201826812934364989758564841924531449 * 3567618738104362790398489 := rfl
  have hBridge15 : (q11EdgeS002G027082E0LogP5 * (q11EdgeS002G027082E0LogY ^ 2)) = N3.frac (794063416134055890270691621815251042797496616798301896094911560283416382545765190630708270475377182431103570972808945467321276068728890961) (2061914333923321988859028233303377707012939636306144389267195922697485024968316061943491842106108298336638371214208106893803025745178754047322580561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2061914333923321988859028233303377707012939636306144389267195922697485024968316061943491842106108298336638371214208106893803025745178754047322580561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2061914333923321988859028233303377707012939636306144389267195922697485024968316061943491842106108298336638371214208106893803025745178754047322580561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (794063416134055890270691621815251042797496616798301896094911560283416382545765190630708270475377182431103570972808945467321276068728890961 : Int) * 2061914333923321988859028233303377707012939636306144389267195922697485024968316061943491842106108298336638371214208106893803025745178754047322580561 = (794063416134055890270691621815251042797496616798301896094911560283416382545765190630708270475377182431103570972808945467321276068728890961 : Int) * 2061914333923321988859028233303377707012939636306144389267195922697485024968316061943491842106108298336638371214208106893803025745178754047322580561 := rfl
  have hBridge19 : (q11EdgeS002G027082E0LogP5 * (q11EdgeS002G027082E0LogY ^ 2)) = q11EdgeS002G027082E0LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G027082E0LogY ^ 2) 5 q11EdgeS002G027082E0LogP5 q11EdgeS002G027082E0LogP6 q11EdgeS002G027082E0LogP5_exact hBridge19
def q11EdgeS002G027082E0LogPositive : QI := ⟨((1921913094051 : Rat) / 1099511627776), ((480478273585 : Rat) / 274877906944)⟩
theorem q11EdgeS002G027082E0LogPositive_exact : logPos q11EdgeS002G027082E0LogArgument q11EdgeS002G027082E0LogK = q11EdgeS002G027082E0LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G027082E0LogArgument q11EdgeS002G027082E0LogK q11EdgeS002G027082E0LogDown q11EdgeS002G027082E0LogUp q11EdgeS002G027082E0LogY q11EdgeS002G027082E0LogH0 q11EdgeS002G027082E0LogP6 q11EdgeS002G027082E0LogPositive
    q11EdgeS002G027082E0LogDown_exact q11EdgeS002G027082E0LogUp_exact q11EdgeS002G027082E0LogY_exact q11EdgeS002G027082E0LogH0_exact q11EdgeS002G027082E0LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G027082E0LogDown = N3.frac (789302481157) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G027082E0LogUp = N3.frac (394651240579) (549755813888) := rfl
  have hBridge6 : q11EdgeS002G027082E0LogY = N3.frac (-310209146619) (1888814108933) := rfl
  have hBridge7 : q11EdgeS002G027082E0LogH0 = N3.frac (224545355007918894781342372675564959819104041469827034430000303319992930212416995214293061567616262859828879004144223152833708) (222511730326397063742932663309647770479054701798629687042281531165379320500451699746609017703322979730521057047464140944607865) := rfl
  have hBridge8 : q11EdgeS002G027082E0LogP6 = N3.frac (794063416134055890270691621815251042797496616798301896094911560283416382545765190630708270475377182431103570972808945467321276068728890961) (2061914333923321988859028233303377707012939636306144389267195922697485024968316061943491842106108298336638371214208106893803025745178754047322580561) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (789302481157 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 789302481156 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G027082E0LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1888814108933 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1888814108932 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-310209146619 : Int) * 1 < (0 : Int) * 1888814108933 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 310209146618 rfl
  have hBridge16 : q11EdgeS002G027082E0LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS002G027082E0LogY) = N3.frac (310209146619) (1888814108933) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-310209146619) (1888814108933))
  have hInt18 : (1888814108933 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (222511730326397063742932663309647770479054701798629687042281531165379320500451699746609017703322979730521057047464140944607865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (420283295643593663201954960225432856259485809117942764731207646583458810310005696880896573661644416112806550830899241265559825441078558045 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-310209146619 : Int) * (224545355007918894781342372675564959819104041469827034430000303319992930212416995214293061567616262859828879004144223152833708 : Int) * (420283295643593663201954960225432856259485809117942764731207646583458810310005696880896573661644416112806550830899241265559825441078558045 : Int) = (-69656022954266918337285870030951669939183289317529030788065925184806159362307098482798057660263067267813500972246986028639246170297433252 : Int) * 1888814108933 * 222511730326397063742932663309647770479054701798629687042281531165379320500451699746609017703322979730521057047464140944607865 := rfl
  have hBridge22 : (q11EdgeS002G027082E0LogY * q11EdgeS002G027082E0LogH0) = N3.frac (-69656022954266918337285870030951669939183289317529030788065925184806159362307098482798057660263067267813500972246986028639246170297433252) (420283295643593663201954960225432856259485809117942764731207646583458810310005696880896573661644416112806550830899241265559825441078558045) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (420283295643593663201954960225432856259485809117942764731207646583458810310005696880896573661644416112806550830899241265559825441078558045 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (420283295643593663201954960225432856259485809117942764731207646583458810310005696880896573661644416112806550830899241265559825441078558045 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-69656022954266918337285870030951669939183289317529030788065925184806159362307098482798057660263067267813500972246986028639246170297433252 : Int) * (420283295643593663201954960225432856259485809117942764731207646583458810310005696880896573661644416112806550830899241265559825441078558045 : Int) = (-139312045908533836674571740061903339878366578635058061576131850369612318724614196965596115320526134535627001944493972057278492340594866504 : Int) * 1 * 420283295643593663201954960225432856259485809117942764731207646583458810310005696880896573661644416112806550830899241265559825441078558045 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS002G027082E0LogY * q11EdgeS002G027082E0LogH0)) = N3.frac (-139312045908533836674571740061903339878366578635058061576131850369612318724614196965596115320526134535627001944493972057278492340594866504) (420283295643593663201954960225432856259485809117942764731207646583458810310005696880896573661644416112806550830899241265559825441078558045) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1888814108933 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (2061914333923321988859028233303377707012939636306144389267195922697485024968316061943491842106108298336638371214208106893803025745178754047322580561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3894572885325559636334010765839208598730782324250507210206556155577380927155641159097308175946203675559114531191620962691843376532499066646696767316735322251413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (310209146619 : Int) * (794063416134055890270691621815251042797496616798301896094911560283416382545765190630708270475377182431103570972808945467321276068728890961 : Int) * (3894572885325559636334010765839208598730782324250507210206556155577380927155641159097308175946203675559114531191620962691843376532499066646696767316735322251413 : Int) = (246325734680313353824121552910222109665461271926540891235932123743796369807365866497907866959712189214097318513878562626747041201182496457082112810859 : Int) * 1888814108933 * 2061914333923321988859028233303377707012939636306144389267195922697485024968316061943491842106108298336638371214208106893803025745178754047322580561 := rfl
  have hBridge32 : ((-q11EdgeS002G027082E0LogY) * q11EdgeS002G027082E0LogP6) = N3.frac (246325734680313353824121552910222109665461271926540891235932123743796369807365866497907866959712189214097318513878562626747041201182496457082112810859) (3894572885325559636334010765839208598730782324250507210206556155577380927155641159097308175946203675559114531191620962691843376532499066646696767316735322251413) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1888814108933 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1888814108933 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3567618738104362790398489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-310209146619 : Int) * (-310209146619 : Int) * (3567618738104362790398489 : Int) = (96229714646088239131161 : Int) * 1888814108933 * 1888814108933 := rfl
  have hBridge37 : (q11EdgeS002G027082E0LogY * q11EdgeS002G027082E0LogY) = N3.frac (96229714646088239131161) (3567618738104362790398489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS002G027082E0LogY ^ 2) = (q11EdgeS002G027082E0LogY * q11EdgeS002G027082E0LogY) := pow_two q11EdgeS002G027082E0LogY
  have hBridge39 : (q11EdgeS002G027082E0LogY ^ 2) = N3.frac (96229714646088239131161) (3567618738104362790398489) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3567618738104362790398489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3567618738104362790398489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3567618738104362790398489 - (96229714646088239131161 : Int) * 1) * (3567618738104362790398489 : Int) = (3471389023458274551267328 : Int) * 1 * 3567618738104362790398489 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS002G027082E0LogY ^ 2)) = N3.frac (3471389023458274551267328) (3567618738104362790398489) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (3894572885325559636334010765839208598730782324250507210206556155577380927155641159097308175946203675559114531191620962691843376532499066646696767316735322251413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3567618738104362790398489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (3789524205818285458254148353130132366645977127237422698942126022894172963165346886460998993754367592029209948666100834417626967074529799518882000504707692363776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3471389023458274551267328 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (246325734680313353824121552910222109665461271926540891235932123743796369807365866497907866959712189214097318513878562626747041201182496457082112810859 : Int) * 3567618738104362790398489 * (3789524205818285458254148353130132366645977127237422698942126022894172963165346886460998993754367592029209948666100834417626967074529799518882000504707692363776 : Int) = (246325734680313353824121552910222109665461271926540891235932123743796369807365866497907866959712189214097318513878562626747041201182496457082112810859 : Int) * 3894572885325559636334010765839208598730782324250507210206556155577380927155641159097308175946203675559114531191620962691843376532499066646696767316735322251413 * (3471389023458274551267328 : Int) := rfl
  have hBridge50 : (((-q11EdgeS002G027082E0LogY) * q11EdgeS002G027082E0LogP6) / ((1 : Rat) - (q11EdgeS002G027082E0LogY ^ 2))) = N3.frac (246325734680313353824121552910222109665461271926540891235932123743796369807365866497907866959712189214097318513878562626747041201182496457082112810859) (3789524205818285458254148353130132366645977127237422698942126022894172963165346886460998993754367592029209948666100834417626967074529799518882000504707692363776) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (3789524205818285458254148353130132366645977127237422698942126022894172963165346886460998993754367592029209948666100834417626967074529799518882000504707692363776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (1894762102909142729127074176565066183322988563618711349471063011447086481582673443230499496877183796014604974333050417208813483537264899759441000252353846181888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (246325734680313353824121552910222109665461271926540891235932123743796369807365866497907866959712189214097318513878562626747041201182496457082112810859 : Int) * (1894762102909142729127074176565066183322988563618711349471063011447086481582673443230499496877183796014604974333050417208813483537264899759441000252353846181888 : Int) = (246325734680313353824121552910222109665461271926540891235932123743796369807365866497907866959712189214097318513878562626747041201182496457082112810859 : Int) * 1 * 3789524205818285458254148353130132366645977127237422698942126022894172963165346886460998993754367592029209948666100834417626967074529799518882000504707692363776 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS002G027082E0LogY) * q11EdgeS002G027082E0LogP6) / ((1 : Rat) - (q11EdgeS002G027082E0LogY ^ 2)))) = N3.frac (246325734680313353824121552910222109665461271926540891235932123743796369807365866497907866959712189214097318513878562626747041201182496457082112810859) (1894762102909142729127074176565066183322988563618711349471063011447086481582673443230499496877183796014604974333050417208813483537264899759441000252353846181888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge61 : (q11EdgeS002G027082E0LogK : Rat) = (3 : Rat) := by simp only [q11EdgeS002G027082E0LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS002G027082E0LogK : Rat) = N3.frac (3) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (3 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS002G027082E0LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((394651240579 : Int) * 1099511627776 - (789302481157 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS002G027082E0LogUp - q11EdgeS002G027082E0LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (789302481157 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (789302481157 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (789302481157 : Int) = (1 : Int) * 1099511627776 * (789302481157 : Int) := rfl
  have hBridge77 : ((q11EdgeS002G027082E0LogUp - q11EdgeS002G027082E0LogDown) / q11EdgeS002G027082E0LogDown) = N3.frac (1) (789302481157) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (420283295643593663201954960225432856259485809117942764731207646583458810310005696880896573661644416112806550830899241265559825441078558045 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (1894762102909142729127074176565066183322988563618711349471063011447086481582673443230499496877183796014604974333050417208813483537264899759441000252353846181888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (729483409620019950713923557977550480579350596993203869546359259407128295409329275643742306297715761465622915118224410625393191161846986407384785097156230780026880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-139312045908533836674571740061903339878366578635058061576131850369612318724614196965596115320526134535627001944493972057278492340594866504 : Int) * 1894762102909142729127074176565066183322988563618711349471063011447086481582673443230499496877183796014604974333050417208813483537264899759441000252353846181888 - (246325734680313353824121552910222109665461271926540891235932123743796369807365866497907866959712189214097318513878562626747041201182496457082112810859 : Int) * 420283295643593663201954960225432856259485809117942764731207646583458810310005696880896573661644416112806550830899241265559825441078558045) * (729483409620019950713923557977550480579350596993203869546359259407128295409329275643742306297715761465622915118224410625393191161846986407384785097156230780026880 : Int) = (-241803153596035201842445592900228710533184150050819695893435038593251704399441866355600583140576696906426188185928316728860487965149675259258852092202655520571371 : Int) * 420283295643593663201954960225432856259485809117942764731207646583458810310005696880896573661644416112806550830899241265559825441078558045 * 1894762102909142729127074176565066183322988563618711349471063011447086481582673443230499496877183796014604974333050417208813483537264899759441000252353846181888 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS002G027082E0LogY * q11EdgeS002G027082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS002G027082E0LogY) * q11EdgeS002G027082E0LogP6) / ((1 : Rat) - (q11EdgeS002G027082E0LogY ^ 2))))) = N3.frac (-241803153596035201842445592900228710533184150050819695893435038593251704399441866355600583140576696906426188185928316728860487965149675259258852092202655520571371) (729483409620019950713923557977550480579350596993203869546359259407128295409329275643742306297715761465622915118224410625393191161846986407384785097156230780026880) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (3 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (2079441541679835928251 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS002G027082E0LogK : Rat) * L2.lo) = N3.frac (2079441541679835928251) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (729483409620019950713923557977550480579350596993203869546359259407128295409329275643742306297715761465622915118224410625393191161846986407384785097156230780026880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (69568959199907298156158786580805824335036334704704653696666646900856809178288390697836142186900688311159411918470803320445365062889765396822432050433753088000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-241803153596035201842445592900228710533184150050819695893435038593251704399441866355600583140576696906426188185928316728860487965149675259258852092202655520571371 : Int) * 1000000000000000000000 + (2079441541679835928251 : Int) * 729483409620019950713923557977550480579350596993203869546359259407128295409329275643742306297715761465622915118224410625393191161846986407384785097156230780026880) * (69568959199907298156158786580805824335036334704704653696666646900856809178288390697836142186900688311159411918470803320445365062889765396822432050433753088000000000000000000000 : Int) = (121604438050659402832373655990939254417033755810153206490788935939737335394650554371002711809788929679583006173072767220607621841410691271523356856353106188608046888478282142213 : Int) * 729483409620019950713923557977550480579350596993203869546359259407128295409329275643742306297715761465622915118224410625393191161846986407384785097156230780026880 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS002G027082E0LogY * q11EdgeS002G027082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS002G027082E0LogY) * q11EdgeS002G027082E0LogP6) / ((1 : Rat) - (q11EdgeS002G027082E0LogY ^ 2))))) + ((q11EdgeS002G027082E0LogK : Rat) * L2.lo)) = N3.frac (121604438050659402832373655990939254417033755810153206490788935939737335394650554371002711809788929679583006173072767220607621841410691271523356856353106188608046888478282142213) (69568959199907298156158786580805824335036334704704653696666646900856809178288390697836142186900688311159411918470803320445365062889765396822432050433753088000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (420283295643593663201954960225432856259485809117942764731207646583458810310005696880896573661644416112806550830899241265559825441078558045 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1894762102909142729127074176565066183322988563618711349471063011447086481582673443230499496877183796014604974333050417208813483537264899759441000252353846181888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (729483409620019950713923557977550480579350596993203869546359259407128295409329275643742306297715761465622915118224410625393191161846986407384785097156230780026880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-139312045908533836674571740061903339878366578635058061576131850369612318724614196965596115320526134535627001944493972057278492340594866504 : Int) * 1894762102909142729127074176565066183322988563618711349471063011447086481582673443230499496877183796014604974333050417208813483537264899759441000252353846181888 + (246325734680313353824121552910222109665461271926540891235932123743796369807365866497907866959712189214097318513878562626747041201182496457082112810859 : Int) * 420283295643593663201954960225432856259485809117942764731207646583458810310005696880896573661644416112806550830899241265559825441078558045) * (729483409620019950713923557977550480579350596993203869546359259407128295409329275643742306297715761465622915118224410625393191161846986407384785097156230780026880 : Int) = (-241803153406364386138604310455655114792313125608414516509998552341583969116718661603928865937187639347447802491073381473173994742554453534348329820249428656209941 : Int) * 420283295643593663201954960225432856259485809117942764731207646583458810310005696880896573661644416112806550830899241265559825441078558045 * 1894762102909142729127074176565066183322988563618711349471063011447086481582673443230499496877183796014604974333050417208813483537264899759441000252353846181888 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS002G027082E0LogY * q11EdgeS002G027082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS002G027082E0LogY) * q11EdgeS002G027082E0LogP6) / ((1 : Rat) - (q11EdgeS002G027082E0LogY ^ 2))))) = N3.frac (-241803153406364386138604310455655114792313125608414516509998552341583969116718661603928865937187639347447802491073381473173994742554453534348329820249428656209941) (729483409620019950713923557977550480579350596993203869546359259407128295409329275643742306297715761465622915118224410625393191161846986407384785097156230780026880) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (729483409620019950713923557977550480579350596993203869546359259407128295409329275643742306297715761465622915118224410625393191161846986407384785097156230780026880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (789302481157 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (729483409620019950713923557977550480579350596993203869546359259407128295409329275643742306297715761465622915118224410625393191161846986407384785097156230780026880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-241803153406364386138604310455655114792313125608414516509998552341583969116718661603928865937187639347447802491073381473173994742554453534348329820249428656209941 : Int) * 789302481157 + (1 : Int) * 729483409620019950713923557977550480579350596993203869546359259407128295409329275643742306297715761465622915118224410625393191161846986407384785097156230780026880) * (729483409620019950713923557977550480579350596993203869546359259407128295409329275643742306297715761465622915118224410625393191161846986407384785097156230780026880 : Int) = (-241803153405440173397564011419308114371227319577014395964750468997547945271516187760808460387272943672037771009839195446886238522390975466431068415183130955694101 : Int) * 729483409620019950713923557977550480579350596993203869546359259407128295409329275643742306297715761465622915118224410625393191161846986407384785097156230780026880 * 789302481157 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS002G027082E0LogY * q11EdgeS002G027082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS002G027082E0LogY) * q11EdgeS002G027082E0LogP6) / ((1 : Rat) - (q11EdgeS002G027082E0LogY ^ 2))))) + ((q11EdgeS002G027082E0LogUp - q11EdgeS002G027082E0LogDown) / q11EdgeS002G027082E0LogDown)) = N3.frac (-241803153405440173397564011419308114371227319577014395964750468997547945271516187760808460387272943672037771009839195446886238522390975466431068415183130955694101) (729483409620019950713923557977550480579350596993203869546359259407128295409329275643742306297715761465622915118224410625393191161846986407384785097156230780026880) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (3 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (1039720770839917964127 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS002G027082E0LogK : Rat) * L2.hi) = N3.frac (1039720770839917964127) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (729483409620019950713923557977550480579350596993203869546359259407128295409329275643742306297715761465622915118224410625393191161846986407384785097156230780026880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (69568959199907298156158786580805824335036334704704653696666646900856809178288390697836142186900688311159411918470803320445365062889765396822432050433753088000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-241803153405440173397564011419308114371227319577014395964750468997547945271516187760808460387272943672037771009839195446886238522390975466431068415183130955694101 : Int) * 500000000000000000000 + (1039720770839917964127 : Int) * 729483409620019950713923557977550480579350596993203869546359259407128295409329275643742306297715761465622915118224410625393191161846986407384785097156230780026880) * (69568959199907298156158786580805824335036334704704653696666646900856809178288390697836142186900688311159411918470803320445365062889765396822432050433753088000000000000000000000 : Int) = (121604438068835961178842584491093812218671271941338542734458695822347977898061347329549684813131724199133295717653443162682504175939935982894202961023160197482885179197454495227 : Int) * 729483409620019950713923557977550480579350596993203869546359259407128295409329275643742306297715761465622915118224410625393191161846986407384785097156230780026880 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS002G027082E0LogY * q11EdgeS002G027082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS002G027082E0LogY) * q11EdgeS002G027082E0LogP6) / ((1 : Rat) - (q11EdgeS002G027082E0LogY ^ 2))))) + ((q11EdgeS002G027082E0LogUp - q11EdgeS002G027082E0LogDown) / q11EdgeS002G027082E0LogDown)) + ((q11EdgeS002G027082E0LogK : Rat) * L2.hi)) = N3.frac (121604438068835961178842584491093812218671271941338542734458695822347977898061347329549684813131724199133295717653443162682504175939935982894202961023160197482885179197454495227) (69568959199907298156158786580805824335036334704704653696666646900856809178288390697836142186900688311159411918470803320445365062889765396822432050433753088000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (69568959199907298156158786580805824335036334704704653696666646900856809178288390697836142186900688311159411918470803320445365062889765396822432050433753088000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1921913094051 : Int) * 69568959199907298156158786580805824335036334704704653696666646900856809178288390697836142186900688311159411918470803320445365062889765396822432050433753088000000000000000000000 ≤ (121604438050659402832373655990939254417033755810153206490788935939737335394650554371002711809788929679583006173072767220607621841410691271523356856353106188608046888478282142213 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 64655526704362489691572954617311116535099284334121535190365510897554540710196414251373568621154038944867300322385587321032471133525106440691518507957222514887937808807952908288 rfl
  have hInt115 : (121604438050659402832373655990939254417033755810153206490788935939737335394650554371002711809788929679583006173072767220607621841410691271523356856353106188608046888478282142213 : Int) * 1099511627776 < ((1921913094051 : Int)+1) * 69568959199907298156158786580805824335036334704704653696666646900856809178288390697836142186900688311159411918470803320445365062889765396822432050433753088000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4913432495544808464585831963494707799937050370583118506301136003302268468091976446462573565746649366292111596085215999412893929364658956130913542476530573112062191192047091711 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS002G027082E0LogY * q11EdgeS002G027082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS002G027082E0LogY) * q11EdgeS002G027082E0LogP6) / ((1 : Rat) - (q11EdgeS002G027082E0LogY ^ 2))))) + ((q11EdgeS002G027082E0LogK : Rat) * L2.lo))) = N3.frac (1921913094051) 1099511627776 := root129_rdn_cert (1921913094051 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (69568959199907298156158786580805824335036334704704653696666646900856809178288390697836142186900688311159411918470803320445365062889765396822432050433753088000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1921913094340 : Int)-1) * 69568959199907298156158786580805824335036334704704653696666646900856809178288390697836142186900688311159411918470803320445365062889765396822432050433753088000000000000000000000 < (121604438068835961178842584491093812218671271941338542734458695822347977898061347329549684813131724199133295717653443162682504175939935982894202961023160197482885179197454495227 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 14132532022551177729338535409179187753681898998408334866661418797206095222041071937528110305186517984969392227910393554684156296470969091991046682844132448298645362727192625151 rfl
  have hInt119 : (121604438068835961178842584491093812218671271941338542734458695822347977898061347329549684813131724199133295717653443162682504175939935982894202961023160197482885179197454495227 : Int) * 1099511627776 ≤ (1921913094340 : Int) * 69568959199907298156158786580805824335036334704704653696666646900856809178288390697836142186900688311159411918470803320445365062889765396822432050433753088000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 55436427177356120426820251171626636581354435706296318830005228103650713956247318760308031881714170326190019690560409765761208766418796304831385367589620639701354637272807374848 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS002G027082E0LogY * q11EdgeS002G027082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS002G027082E0LogY) * q11EdgeS002G027082E0LogP6) / ((1 : Rat) - (q11EdgeS002G027082E0LogY ^ 2))))) + ((q11EdgeS002G027082E0LogUp - q11EdgeS002G027082E0LogDown) / q11EdgeS002G027082E0LogDown)) + ((q11EdgeS002G027082E0LogK : Rat) * L2.hi))) = N3.frac (1921913094340) 1099511627776 := root129_rup_cert (1921913094340 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS002G027082E0LogPositive.lo = N3.frac (1921913094051) (1099511627776) := rfl
  have hBridge122 : q11EdgeS002G027082E0LogPositive.hi = N3.frac (480478273585) (274877906944) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1921913094051 : Int) * 1099511627776 = (1921913094051 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS002G027082E0LogY * q11EdgeS002G027082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS002G027082E0LogY) * q11EdgeS002G027082E0LogP6) / ((1 : Rat) - (q11EdgeS002G027082E0LogY ^ 2))))) + ((q11EdgeS002G027082E0LogK : Rat) * L2.lo))) = q11EdgeS002G027082E0LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1921913094340 : Int) * 274877906944 = (480478273585 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS002G027082E0LogY * q11EdgeS002G027082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS002G027082E0LogY) * q11EdgeS002G027082E0LogP6) / ((1 : Rat) - (q11EdgeS002G027082E0LogY ^ 2))))) + ((q11EdgeS002G027082E0LogUp - q11EdgeS002G027082E0LogDown) / q11EdgeS002G027082E0LogDown)) + ((q11EdgeS002G027082E0LogK : Rat) * L2.hi))) = q11EdgeS002G027082E0LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS002G027082E0LogValue : QI := ⟨((1921913094051 : Rat) / 1099511627776), ((480478273585 : Rat) / 274877906944)⟩
theorem q11EdgeS002G027082E0LogValue_exact : logI q11EdgeS002G027082E0LogArgument = q11EdgeS002G027082E0LogValue := by
  refine q11LogI082_exact q11EdgeS002G027082E0LogArgument q11EdgeS002G027082E0LogK q11EdgeS002G027082E0LogPositive q11EdgeS002G027082E0LogValue q11EdgeS002G027082E0LogK_exact q11EdgeS002G027082E0LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G027082E0LogArgument = N3.frac (145540954864264025860160786281624709229531121) (25342624660862329788976982382332178025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25342624660862329788976982382332178025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25342624660862329788976982382332178024999999 rfl
  have hInt7 : (0 : Int) * 25342624660862329788976982382332178025000000 < (145540954864264025860160786281624709229531121 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 145540954864264025860160786281624709229531120 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G027082E0LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G027082E0LogPositive.lo = N3.frac (1921913094051) (1099511627776) := rfl
  have hBridge10 : q11EdgeS002G027082E0LogPositive.hi = N3.frac (480478273585) (274877906944) := rfl
  have hBridge11 : q11EdgeS002G027082E0LogValue.lo = N3.frac (1921913094051) (1099511627776) := rfl
  have hBridge12 : q11EdgeS002G027082E0LogValue.hi = N3.frac (480478273585) (274877906944) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1921913094051 : Int) * 1099511627776 = (1921913094051 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS002G027082E0LogPositive.lo = q11EdgeS002G027082E0LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (480478273585 : Int) * 274877906944 = (480478273585 : Int) * 274877906944 := rfl
  have hBridge20 : q11EdgeS002G027082E0LogPositive.hi = q11EdgeS002G027082E0LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G027082E0AtanMagnitude : Rat := ((12026871290021308214489 : Rat) / 946214477550000000000)
def q11EdgeS002G027082E0AtanReduced : Rat := ((946214477550000000000 : Rat) / 12026871290021308214489)
def q11EdgeS002G027082E0AtanRatio : Rat := ((946214477550000000000 : Rat) / 12026871290021308214489)
def q11EdgeS002G027082E0AtanDown : Rat := ((43252055973 : Rat) / 549755813888)
def q11EdgeS002G027082E0AtanUp : Rat := ((86504111947 : Rat) / 1099511627776)
def q11EdgeS002G027082E0AtanIndex : Nat := 0
theorem q11EdgeS002G027082E0AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G027082E0AtanArgument = q11EdgeS002G027082E0AtanMagnitude := by
  have hBridge1 : q11EdgeS002G027082E0AtanArgument = N3.frac (12026871290021308214489) (946214477550000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (946214477550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 946214477549999999999 rfl
  have hInt5 : (0 : Int) * 946214477550000000000 ≤ (12026871290021308214489 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12026871290021308214489 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G027082E0AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G027082E0AtanMagnitude = N3.frac (12026871290021308214489) (946214477550000000000) := rfl
  have hInt8 : (946214477550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (946214477550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (12026871290021308214489 : Int) * 946214477550000000000 = (12026871290021308214489 : Int) * 946214477550000000000 := rfl
  have hBridge11 : q11EdgeS002G027082E0AtanArgument = q11EdgeS002G027082E0AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G027082E0AtanReduced_exact : q11AtanPArg082 q11EdgeS002G027082E0AtanMagnitude = q11EdgeS002G027082E0AtanReduced := by
  have hBridge1 : q11EdgeS002G027082E0AtanMagnitude = N3.frac (12026871290021308214489) (946214477550000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (946214477550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 946214477549999999999 rfl
  have hInt5 : (1 : Int) * 946214477550000000000 < (12026871290021308214489 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11080656812471308214488 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G027082E0AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (946214477550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (12026871290021308214489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (12026871290021308214489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 946214477550000000000 * (12026871290021308214489 : Int) = (946214477550000000000 : Int) * 1 * (12026871290021308214489 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G027082E0AtanMagnitude) = N3.frac (946214477550000000000) (12026871290021308214489) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G027082E0AtanReduced = N3.frac (946214477550000000000) (12026871290021308214489) := rfl
  have hInt14 : (12026871290021308214489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (12026871290021308214489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (946214477550000000000 : Int) * 12026871290021308214489 = (946214477550000000000 : Int) * 12026871290021308214489 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G027082E0AtanMagnitude) = q11EdgeS002G027082E0AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G027082E0AtanIndex_exact : atIdx q11EdgeS002G027082E0AtanReduced = q11EdgeS002G027082E0AtanIndex := by
  have hBridge1 : q11EdgeS002G027082E0AtanReduced = N3.frac (946214477550000000000) (12026871290021308214489) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (12026871290021308214489 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12026871290021308214488 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (946214477550000000000 : Int) * 8 < (1 : Int) * 12026871290021308214489 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4457155469621308214488 rfl
  have hBridge13 : q11EdgeS002G027082E0AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS002G027082E0AtanIndex]
theorem q11EdgeS002G027082E0AtanRatio_exact : (q11EdgeS002G027082E0AtanReduced - (q11EdgeS002G027082E0AtanIndex : Rat) / 4) / (1 + q11EdgeS002G027082E0AtanReduced * ((q11EdgeS002G027082E0AtanIndex : Rat) / 4)) = q11EdgeS002G027082E0AtanRatio := by
  have hBridge1 : q11EdgeS002G027082E0AtanReduced = N3.frac (946214477550000000000) (12026871290021308214489) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS002G027082E0AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS002G027082E0AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS002G027082E0AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G027082E0AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (12026871290021308214489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (12026871290021308214489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((946214477550000000000 : Int) * 1 - (0 : Int) * 12026871290021308214489) * (12026871290021308214489 : Int) = (946214477550000000000 : Int) * 12026871290021308214489 * 1 := rfl
  have hBridge16 : (q11EdgeS002G027082E0AtanReduced - ((q11EdgeS002G027082E0AtanIndex : Rat) / (4 : Rat))) = N3.frac (946214477550000000000) (12026871290021308214489) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (12026871290021308214489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (946214477550000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 12026871290021308214489 * 1 := rfl
  have hBridge22 : (q11EdgeS002G027082E0AtanReduced * ((q11EdgeS002G027082E0AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G027082E0AtanReduced * ((q11EdgeS002G027082E0AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (12026871290021308214489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (12026871290021308214489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (946214477550000000000 : Int) * 1 * (12026871290021308214489 : Int) = (946214477550000000000 : Int) * 12026871290021308214489 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G027082E0AtanReduced - ((q11EdgeS002G027082E0AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G027082E0AtanReduced * ((q11EdgeS002G027082E0AtanIndex : Rat) / (4 : Rat))))) = N3.frac (946214477550000000000) (12026871290021308214489) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G027082E0AtanRatio = N3.frac (946214477550000000000) (12026871290021308214489) := rfl
  have hInt35 : (12026871290021308214489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (12026871290021308214489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (946214477550000000000 : Int) * 12026871290021308214489 = (946214477550000000000 : Int) * 12026871290021308214489 := rfl
  have hBridge38 : ((q11EdgeS002G027082E0AtanReduced - ((q11EdgeS002G027082E0AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G027082E0AtanReduced * ((q11EdgeS002G027082E0AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G027082E0AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G027082E0AtanDown_exact : rdn q11EdgeS002G027082E0AtanRatio = q11EdgeS002G027082E0AtanDown := by
  have hBridge1 : q11EdgeS002G027082E0AtanRatio = N3.frac (946214477550000000000) (12026871290021308214489) := rfl
  have hInt2 : 0 < (12026871290021308214489 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (86504111946 : Int) * 12026871290021308214489 ≤ (946214477550000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4081229917274164814406 rfl
  have hInt4 : (946214477550000000000 : Int) * 1099511627776 < ((86504111946 : Int)+1) * 12026871290021308214489 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7945641372747143400082 rfl
  have hBridge5 : (rdn q11EdgeS002G027082E0AtanRatio) = N3.frac (86504111946) 1099511627776 := root129_rdn_cert (86504111946 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G027082E0AtanDown = N3.frac (43252055973) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (86504111946 : Int) * 549755813888 = (43252055973 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G027082E0AtanRatio) = q11EdgeS002G027082E0AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G027082E0AtanUp_exact : rup q11EdgeS002G027082E0AtanRatio = q11EdgeS002G027082E0AtanUp := by
  have hBridge1 : q11EdgeS002G027082E0AtanRatio = N3.frac (946214477550000000000) (12026871290021308214489) := rfl
  have hInt2 : 0 < (12026871290021308214489 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((86504111947 : Int)-1) * 12026871290021308214489 < (946214477550000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4081229917274164814405 rfl
  have hInt4 : (946214477550000000000 : Int) * 1099511627776 ≤ (86504111947 : Int) * 12026871290021308214489 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7945641372747143400083 rfl
  have hBridge5 : (rup q11EdgeS002G027082E0AtanRatio) = N3.frac (86504111947) 1099511627776 := root129_rup_cert (86504111947 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G027082E0AtanUp = N3.frac (86504111947) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (86504111947 : Int) * 1099511627776 = (86504111947 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G027082E0AtanRatio) = q11EdgeS002G027082E0AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G027082E0AtanH0 : Rat := ((138409956828137905156295663102539668375505726708697099262301729760047015613626448079491412498832657464647388579883315939 : Rat) / (55 * 2 ^ 390))
def q11EdgeS002G027082E0AtanH1 : Rat := ((457206662266309253004515188724381137012061197436897426292228286909927229847748544254182265982767 : Rat) / (165 * 2 ^ 312))
def q11EdgeS002G027082E0AtanH2 : Rat := ((302340636787684863967789285671919101288729384203428309304929888539662099 : Rat) / (55 * 2 ^ 234))
def q11EdgeS002G027082E0AtanH3 : Rat := ((999969591530043087971907654597305322560184162455 : Rat) / (77 * 2 ^ 156))
def q11EdgeS002G027082E0AtanH4 : Rat := ((3307709340827206505651423 : Rat) / (99 * 2 ^ 78))
def q11EdgeS002G027082E0AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G027082E0AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G027082E0AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G027082E0AtanP1 : Rat := ((1870740345891524976729 : Rat) / (1 * 2 ^ 78))
def q11EdgeS002G027082E0AtanP2 : Rat := ((3499669441746342510879069647141643991539441 : Rat) / (1 * 2 ^ 156))
def q11EdgeS002G027082E0AtanP3 : Rat := ((6546972821958552908902177433105113341100795338371147810410668489 : Rat) / (1 * 2 ^ 234))
def q11EdgeS002G027082E0AtanP4 : Rat := ((12247686201493156637242407324769803145981469676714626796178377793233879233589058592481 : Rat) / (1 * 2 ^ 312))
def q11EdgeS002G027082E0AtanP5 : Rat := ((22912240720952165518464181803440677667842797841627200142627209962091533991378535616903002162755641019374649 : Rat) / (1 * 2 ^ 390))
def q11EdgeS002G027082E0AtanP6 : Rat := ((42862853131463937726064912883682271429506506449966464093589417005519702062986560559391571549978780693482042084825366787857543121 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS002G027082E0AtanH6_exact : hsum (-q11EdgeS002G027082E0AtanDown ^ 2) 6 0 = q11EdgeS002G027082E0AtanH6 := by
  have hBridge1 : q11EdgeS002G027082E0AtanDown = N3.frac (43252055973) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (43252055973 : Int) * (43252055973 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1870740345891524976729 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G027082E0AtanDown * q11EdgeS002G027082E0AtanDown) = N3.frac (1870740345891524976729) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G027082E0AtanDown ^ 2) = (q11EdgeS002G027082E0AtanDown * q11EdgeS002G027082E0AtanDown) := pow_two q11EdgeS002G027082E0AtanDown
  have hBridge8 : (q11EdgeS002G027082E0AtanDown ^ 2) = N3.frac (1870740345891524976729) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G027082E0AtanDown ^ 2)) = N3.frac (-1870740345891524976729) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1870740345891524976729) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G027082E0AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G027082E0AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G027082E0AtanH5_exact : hsum (-q11EdgeS002G027082E0AtanDown ^ 2) 5 1 = q11EdgeS002G027082E0AtanH5 := by
  have hBridge1 : q11EdgeS002G027082E0AtanDown = N3.frac (43252055973) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (43252055973 : Int) * (43252055973 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1870740345891524976729 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G027082E0AtanDown * q11EdgeS002G027082E0AtanDown) = N3.frac (1870740345891524976729) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G027082E0AtanDown ^ 2) = (q11EdgeS002G027082E0AtanDown * q11EdgeS002G027082E0AtanDown) := pow_two q11EdgeS002G027082E0AtanDown
  have hBridge8 : (q11EdgeS002G027082E0AtanDown ^ 2) = N3.frac (1870740345891524976729) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G027082E0AtanDown ^ 2)) = N3.frac (-1870740345891524976729) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1870740345891524976729) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G027082E0AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G027082E0AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-1870740345891524976729 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G027082E0AtanDown ^ 2)) * q11EdgeS002G027082E0AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G027082E0AtanDown ^ 2)) * q11EdgeS002G027082E0AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G027082E0AtanDown ^ 2)) * q11EdgeS002G027082E0AtanH6)) = q11EdgeS002G027082E0AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G027082E0AtanDown ^ 2) 5 0 q11EdgeS002G027082E0AtanH6 q11EdgeS002G027082E0AtanH5 q11EdgeS002G027082E0AtanH6_exact hBridge33
private theorem root158SharedFracBridge_3d29ad3d94afd928 : q11EdgeS002G027082E0AtanH4 = N3.frac (3307709340827206505651423) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS002G027082E0AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G027082E0AtanH4_exact : hsum (-q11EdgeS002G027082E0AtanDown ^ 2) 4 2 = q11EdgeS002G027082E0AtanH4 := by
  have hBridge1 : q11EdgeS002G027082E0AtanDown = N3.frac (43252055973) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (43252055973 : Int) * (43252055973 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1870740345891524976729 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G027082E0AtanDown * q11EdgeS002G027082E0AtanDown) = N3.frac (1870740345891524976729) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G027082E0AtanDown ^ 2) = (q11EdgeS002G027082E0AtanDown * q11EdgeS002G027082E0AtanDown) := pow_two q11EdgeS002G027082E0AtanDown
  have hBridge8 : (q11EdgeS002G027082E0AtanDown ^ 2) = N3.frac (1870740345891524976729) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G027082E0AtanDown ^ 2)) = N3.frac (-1870740345891524976729) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1870740345891524976729) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G027082E0AtanH4 = N3.frac (3307709340827206505651423) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_3d29ad3d94afd928
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G027082E0AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-1870740345891524976729 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-1870740345891524976729 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G027082E0AtanDown ^ 2)) * q11EdgeS002G027082E0AtanH5) = N3.frac (-1870740345891524976729) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-1870740345891524976729 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3307709340827206505651423 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G027082E0AtanDown ^ 2)) * q11EdgeS002G027082E0AtanH5)) = N3.frac (3307709340827206505651423) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3307709340827206505651423 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3307709340827206505651423 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G027082E0AtanDown ^ 2)) * q11EdgeS002G027082E0AtanH5)) = q11EdgeS002G027082E0AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G027082E0AtanDown ^ 2) 4 1 q11EdgeS002G027082E0AtanH5 q11EdgeS002G027082E0AtanH4 q11EdgeS002G027082E0AtanH5_exact hBridge33
private theorem root158SharedFracBridge_75a9c1a122a09e39 : q11EdgeS002G027082E0AtanH3 = N3.frac (999969591530043087971907654597305322560184162455) (((77 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS002G027082E0AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G027082E0AtanH3_exact : hsum (-q11EdgeS002G027082E0AtanDown ^ 2) 3 3 = q11EdgeS002G027082E0AtanH3 := by
  have hBridge1 : q11EdgeS002G027082E0AtanDown = N3.frac (43252055973) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (43252055973 : Int) * (43252055973 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1870740345891524976729 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G027082E0AtanDown * q11EdgeS002G027082E0AtanDown) = N3.frac (1870740345891524976729) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G027082E0AtanDown ^ 2) = (q11EdgeS002G027082E0AtanDown * q11EdgeS002G027082E0AtanDown) := pow_two q11EdgeS002G027082E0AtanDown
  have hBridge8 : (q11EdgeS002G027082E0AtanDown ^ 2) = N3.frac (1870740345891524976729) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G027082E0AtanDown ^ 2)) = N3.frac (-1870740345891524976729) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1870740345891524976729) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G027082E0AtanH3 = N3.frac (999969591530043087971907654597305322560184162455) (((77 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_75a9c1a122a09e39
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G027082E0AtanH4 = N3.frac (3307709340827206505651423) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_3d29ad3d94afd928
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-1870740345891524976729 : Int) * (3307709340827206505651423 : Int) * (((11 * 2 ^ 156 : Nat) : Int) : Int) = (-687540590707524041875095413591321921895637263 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G027082E0AtanDown ^ 2)) * q11EdgeS002G027082E0AtanH4) = N3.frac (-687540590707524041875095413591321921895637263) (((11 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 156 : Nat) : Int) + (-687540590707524041875095413591321921895637263 : Int) * 7) * (((77 * 2 ^ 156 : Nat) : Int) : Int) = (999969591530043087971907654597305322560184162455 : Int) * 7 * ((11 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G027082E0AtanDown ^ 2)) * q11EdgeS002G027082E0AtanH4)) = N3.frac (999969591530043087971907654597305322560184162455) (((77 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (999969591530043087971907654597305322560184162455 : Int) * ((77 * 2 ^ 156 : Nat) : Int) = (999969591530043087971907654597305322560184162455 : Int) * ((77 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G027082E0AtanDown ^ 2)) * q11EdgeS002G027082E0AtanH4)) = q11EdgeS002G027082E0AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G027082E0AtanDown ^ 2) 3 2 q11EdgeS002G027082E0AtanH4 q11EdgeS002G027082E0AtanH3 q11EdgeS002G027082E0AtanH4_exact hBridge33
private theorem root158SharedFracBridge_6ecbd10a0177b4ae : q11EdgeS002G027082E0AtanH2 = N3.frac (302340636787684863967789285671919101288729384203428309304929888539662099) (((55 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS002G027082E0AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G027082E0AtanH2_exact : hsum (-q11EdgeS002G027082E0AtanDown ^ 2) 2 4 = q11EdgeS002G027082E0AtanH2 := by
  have hBridge1 : q11EdgeS002G027082E0AtanDown = N3.frac (43252055973) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (43252055973 : Int) * (43252055973 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1870740345891524976729 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G027082E0AtanDown * q11EdgeS002G027082E0AtanDown) = N3.frac (1870740345891524976729) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G027082E0AtanDown ^ 2) = (q11EdgeS002G027082E0AtanDown * q11EdgeS002G027082E0AtanDown) := pow_two q11EdgeS002G027082E0AtanDown
  have hBridge8 : (q11EdgeS002G027082E0AtanDown ^ 2) = N3.frac (1870740345891524976729) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G027082E0AtanDown ^ 2)) = N3.frac (-1870740345891524976729) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1870740345891524976729) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G027082E0AtanH2 = N3.frac (302340636787684863967789285671919101288729384203428309304929888539662099) (((55 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_6ecbd10a0177b4ae
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G027082E0AtanH3 = N3.frac (999969591530043087971907654597305322560184162455) (((77 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_75a9c1a122a09e39
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((11 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-1870740345891524976729 : Int) * (999969591530043087971907654597305322560184162455 : Int) * (((11 * 2 ^ 234 : Nat) : Int) : Int) = (-267240494219988535867994453654003723823882114413739824444235461501385 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((77 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G027082E0AtanDown ^ 2)) * q11EdgeS002G027082E0AtanH3) = N3.frac (-267240494219988535867994453654003723823882114413739824444235461501385) (((11 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((55 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 234 : Nat) : Int) + (-267240494219988535867994453654003723823882114413739824444235461501385 : Int) * 5) * (((55 * 2 ^ 234 : Nat) : Int) : Int) = (302340636787684863967789285671919101288729384203428309304929888539662099 : Int) * 5 * ((11 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G027082E0AtanDown ^ 2)) * q11EdgeS002G027082E0AtanH3)) = N3.frac (302340636787684863967789285671919101288729384203428309304929888539662099) (((55 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((55 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt31 : (((55 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt32 : (302340636787684863967789285671919101288729384203428309304929888539662099 : Int) * ((55 * 2 ^ 234 : Nat) : Int) = (302340636787684863967789285671919101288729384203428309304929888539662099 : Int) * ((55 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G027082E0AtanDown ^ 2)) * q11EdgeS002G027082E0AtanH3)) = q11EdgeS002G027082E0AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G027082E0AtanDown ^ 2) 2 3 q11EdgeS002G027082E0AtanH3 q11EdgeS002G027082E0AtanH2 q11EdgeS002G027082E0AtanH3_exact hBridge33
private theorem root158SharedFracBridge_cb73592fb66f5380 : q11EdgeS002G027082E0AtanH1 = N3.frac (457206662266309253004515188724381137012061197436897426292228286909927229847748544254182265982767) (((165 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS002G027082E0AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G027082E0AtanH1_exact : hsum (-q11EdgeS002G027082E0AtanDown ^ 2) 1 5 = q11EdgeS002G027082E0AtanH1 := by
  have hBridge1 : q11EdgeS002G027082E0AtanDown = N3.frac (43252055973) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (43252055973 : Int) * (43252055973 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1870740345891524976729 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G027082E0AtanDown * q11EdgeS002G027082E0AtanDown) = N3.frac (1870740345891524976729) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G027082E0AtanDown ^ 2) = (q11EdgeS002G027082E0AtanDown * q11EdgeS002G027082E0AtanDown) := pow_two q11EdgeS002G027082E0AtanDown
  have hBridge8 : (q11EdgeS002G027082E0AtanDown ^ 2) = N3.frac (1870740345891524976729) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G027082E0AtanDown ^ 2)) = N3.frac (-1870740345891524976729) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1870740345891524976729) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G027082E0AtanH1 = N3.frac (457206662266309253004515188724381137012061197436897426292228286909927229847748544254182265982767) (((165 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_cb73592fb66f5380
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G027082E0AtanH2 = N3.frac (302340636787684863967789285671919101288729384203428309304929888539662099) (((55 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_6ecbd10a0177b4ae
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((55 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt22 : (((55 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt23 : (-1870740345891524976729 : Int) * (302340636787684863967789285671919101288729384203428309304929888539662099 : Int) * (((55 * 2 ^ 312 : Nat) : Int) : Int) = (-565600827441257503346751986827858369871200762721564083693811173542596454311982971604498294171 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((55 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G027082E0AtanDown ^ 2)) * q11EdgeS002G027082E0AtanH2) = N3.frac (-565600827441257503346751986827858369871200762721564083693811173542596454311982971604498294171) (((55 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((55 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt27 : (((165 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 165 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 164)
  have hInt28 : ((1 : Int) * ((55 * 2 ^ 312 : Nat) : Int) + (-565600827441257503346751986827858369871200762721564083693811173542596454311982971604498294171 : Int) * 3) * (((165 * 2 ^ 312 : Nat) : Int) : Int) = (457206662266309253004515188724381137012061197436897426292228286909927229847748544254182265982767 : Int) * 3 * ((55 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G027082E0AtanDown ^ 2)) * q11EdgeS002G027082E0AtanH2)) = N3.frac (457206662266309253004515188724381137012061197436897426292228286909927229847748544254182265982767) (((165 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((165 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 165 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 164)
  have hInt31 : (((165 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 165 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 164)
  have hInt32 : (457206662266309253004515188724381137012061197436897426292228286909927229847748544254182265982767 : Int) * ((165 * 2 ^ 312 : Nat) : Int) = (457206662266309253004515188724381137012061197436897426292228286909927229847748544254182265982767 : Int) * ((165 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G027082E0AtanDown ^ 2)) * q11EdgeS002G027082E0AtanH2)) = q11EdgeS002G027082E0AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G027082E0AtanDown ^ 2) 1 4 q11EdgeS002G027082E0AtanH2 q11EdgeS002G027082E0AtanH1 q11EdgeS002G027082E0AtanH2_exact hBridge33
private theorem root158SharedFracBridge_ed774ff18a6f0cbf : q11EdgeS002G027082E0AtanH0 = N3.frac (138409956828137905156295663102539668375505726708697099262301729760047015613626448079491412498832657464647388579883315939) (((55 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS002G027082E0AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G027082E0AtanH0_exact : hsum (-q11EdgeS002G027082E0AtanDown ^ 2) 0 6 = q11EdgeS002G027082E0AtanH0 := by
  have hBridge1 : q11EdgeS002G027082E0AtanDown = N3.frac (43252055973) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (43252055973 : Int) * (43252055973 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1870740345891524976729 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G027082E0AtanDown * q11EdgeS002G027082E0AtanDown) = N3.frac (1870740345891524976729) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G027082E0AtanDown ^ 2) = (q11EdgeS002G027082E0AtanDown * q11EdgeS002G027082E0AtanDown) := pow_two q11EdgeS002G027082E0AtanDown
  have hBridge8 : (q11EdgeS002G027082E0AtanDown ^ 2) = N3.frac (1870740345891524976729) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G027082E0AtanDown ^ 2)) = N3.frac (-1870740345891524976729) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1870740345891524976729) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G027082E0AtanH0 = N3.frac (138409956828137905156295663102539668375505726708697099262301729760047015613626448079491412498832657464647388579883315939) (((55 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_ed774ff18a6f0cbf
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G027082E0AtanH1 = N3.frac (457206662266309253004515188724381137012061197436897426292228286909927229847748544254182265982767) (((165 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_cb73592fb66f5380
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((165 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 165 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 164)
  have hInt22 : (((55 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt23 : (-1870740345891524976729 : Int) * (457206662266309253004515188724381137012061197436897426292228286909927229847748544254182265982767 : Int) * (((55 * 2 ^ 390 : Nat) : Int) : Int) = (-285104983170661670926558049965852218374955523341273008876263022897925022043733272686804718362245590991941945996676381 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((165 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G027082E0AtanDown ^ 2)) * q11EdgeS002G027082E0AtanH1) = N3.frac (-285104983170661670926558049965852218374955523341273008876263022897925022043733272686804718362245590991941945996676381) (((55 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((55 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt27 : (((55 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt28 : ((1 : Int) * ((55 * 2 ^ 390 : Nat) : Int) + (-285104983170661670926558049965852218374955523341273008876263022897925022043733272686804718362245590991941945996676381 : Int) * 1) * (((55 * 2 ^ 390 : Nat) : Int) : Int) = (138409956828137905156295663102539668375505726708697099262301729760047015613626448079491412498832657464647388579883315939 : Int) * 1 * ((55 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G027082E0AtanDown ^ 2)) * q11EdgeS002G027082E0AtanH1)) = N3.frac (138409956828137905156295663102539668375505726708697099262301729760047015613626448079491412498832657464647388579883315939) (((55 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((55 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt31 : (((55 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt32 : (138409956828137905156295663102539668375505726708697099262301729760047015613626448079491412498832657464647388579883315939 : Int) * ((55 * 2 ^ 390 : Nat) : Int) = (138409956828137905156295663102539668375505726708697099262301729760047015613626448079491412498832657464647388579883315939 : Int) * ((55 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G027082E0AtanDown ^ 2)) * q11EdgeS002G027082E0AtanH1)) = q11EdgeS002G027082E0AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G027082E0AtanDown ^ 2) 0 5 q11EdgeS002G027082E0AtanH1 q11EdgeS002G027082E0AtanH0 q11EdgeS002G027082E0AtanH1_exact hBridge33
theorem q11EdgeS002G027082E0AtanP0_exact : (q11EdgeS002G027082E0AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G027082E0AtanP0 := by
  have hBridge1 : q11EdgeS002G027082E0AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G027082E0AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_992b38661186215b : q11EdgeS002G027082E0AtanP1 = N3.frac (1870740345891524976729) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS002G027082E0AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G027082E0AtanP1_exact : (q11EdgeS002G027082E0AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G027082E0AtanP1 := by
  have hBridge1 : q11EdgeS002G027082E0AtanP1 = N3.frac (1870740345891524976729) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_992b38661186215b
  have hBridge2 : q11EdgeS002G027082E0AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G027082E0AtanDown = N3.frac (43252055973) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (43252055973 : Int) * (43252055973 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1870740345891524976729 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G027082E0AtanDown * q11EdgeS002G027082E0AtanDown) = N3.frac (1870740345891524976729) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G027082E0AtanDown ^ 2) = (q11EdgeS002G027082E0AtanDown * q11EdgeS002G027082E0AtanDown) := pow_two q11EdgeS002G027082E0AtanDown
  have hBridge10 : (q11EdgeS002G027082E0AtanDown ^ 2) = N3.frac (1870740345891524976729) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (1870740345891524976729 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1870740345891524976729 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G027082E0AtanP0 * (q11EdgeS002G027082E0AtanDown ^ 2)) = N3.frac (1870740345891524976729) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1870740345891524976729 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (1870740345891524976729 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G027082E0AtanP0 * (q11EdgeS002G027082E0AtanDown ^ 2)) = q11EdgeS002G027082E0AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G027082E0AtanDown ^ 2) 0 q11EdgeS002G027082E0AtanP0 q11EdgeS002G027082E0AtanP1 q11EdgeS002G027082E0AtanP0_exact hBridge19
private theorem root158SharedFracBridge_4d5fa6f9edb1ec28 : q11EdgeS002G027082E0AtanP2 = N3.frac (3499669441746342510879069647141643991539441) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS002G027082E0AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G027082E0AtanP2_exact : (q11EdgeS002G027082E0AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G027082E0AtanP2 := by
  have hBridge1 : q11EdgeS002G027082E0AtanP2 = N3.frac (3499669441746342510879069647141643991539441) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_4d5fa6f9edb1ec28
  have hBridge2 : q11EdgeS002G027082E0AtanP1 = N3.frac (1870740345891524976729) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_992b38661186215b
  have hBridge3 : q11EdgeS002G027082E0AtanDown = N3.frac (43252055973) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (43252055973 : Int) * (43252055973 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1870740345891524976729 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G027082E0AtanDown * q11EdgeS002G027082E0AtanDown) = N3.frac (1870740345891524976729) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G027082E0AtanDown ^ 2) = (q11EdgeS002G027082E0AtanDown * q11EdgeS002G027082E0AtanDown) := pow_two q11EdgeS002G027082E0AtanDown
  have hBridge10 : (q11EdgeS002G027082E0AtanDown ^ 2) = N3.frac (1870740345891524976729) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1870740345891524976729 : Int) * (1870740345891524976729 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (3499669441746342510879069647141643991539441 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G027082E0AtanP1 * (q11EdgeS002G027082E0AtanDown ^ 2)) = N3.frac (3499669441746342510879069647141643991539441) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3499669441746342510879069647141643991539441 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (3499669441746342510879069647141643991539441 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G027082E0AtanP1 * (q11EdgeS002G027082E0AtanDown ^ 2)) = q11EdgeS002G027082E0AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G027082E0AtanDown ^ 2) 1 q11EdgeS002G027082E0AtanP1 q11EdgeS002G027082E0AtanP2 q11EdgeS002G027082E0AtanP1_exact hBridge19
private theorem root158SharedFracBridge_db94c2aa3a606b49 : q11EdgeS002G027082E0AtanP3 = N3.frac (6546972821958552908902177433105113341100795338371147810410668489) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS002G027082E0AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G027082E0AtanP3_exact : (q11EdgeS002G027082E0AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G027082E0AtanP3 := by
  have hBridge1 : q11EdgeS002G027082E0AtanP3 = N3.frac (6546972821958552908902177433105113341100795338371147810410668489) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_db94c2aa3a606b49
  have hBridge2 : q11EdgeS002G027082E0AtanP2 = N3.frac (3499669441746342510879069647141643991539441) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_4d5fa6f9edb1ec28
  have hBridge3 : q11EdgeS002G027082E0AtanDown = N3.frac (43252055973) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (43252055973 : Int) * (43252055973 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1870740345891524976729 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G027082E0AtanDown * q11EdgeS002G027082E0AtanDown) = N3.frac (1870740345891524976729) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G027082E0AtanDown ^ 2) = (q11EdgeS002G027082E0AtanDown * q11EdgeS002G027082E0AtanDown) := pow_two q11EdgeS002G027082E0AtanDown
  have hBridge10 : (q11EdgeS002G027082E0AtanDown ^ 2) = N3.frac (1870740345891524976729) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3499669441746342510879069647141643991539441 : Int) * (1870740345891524976729 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (6546972821958552908902177433105113341100795338371147810410668489 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G027082E0AtanP2 * (q11EdgeS002G027082E0AtanDown ^ 2)) = N3.frac (6546972821958552908902177433105113341100795338371147810410668489) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (6546972821958552908902177433105113341100795338371147810410668489 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (6546972821958552908902177433105113341100795338371147810410668489 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G027082E0AtanP2 * (q11EdgeS002G027082E0AtanDown ^ 2)) = q11EdgeS002G027082E0AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G027082E0AtanDown ^ 2) 2 q11EdgeS002G027082E0AtanP2 q11EdgeS002G027082E0AtanP3 q11EdgeS002G027082E0AtanP2_exact hBridge19
private theorem root158SharedFracBridge_ad3dfecacb2a91e4 : q11EdgeS002G027082E0AtanP4 = N3.frac (12247686201493156637242407324769803145981469676714626796178377793233879233589058592481) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS002G027082E0AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G027082E0AtanP4_exact : (q11EdgeS002G027082E0AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G027082E0AtanP4 := by
  have hBridge1 : q11EdgeS002G027082E0AtanP4 = N3.frac (12247686201493156637242407324769803145981469676714626796178377793233879233589058592481) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_ad3dfecacb2a91e4
  have hBridge2 : q11EdgeS002G027082E0AtanP3 = N3.frac (6546972821958552908902177433105113341100795338371147810410668489) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_db94c2aa3a606b49
  have hBridge3 : q11EdgeS002G027082E0AtanDown = N3.frac (43252055973) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (43252055973 : Int) * (43252055973 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1870740345891524976729 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G027082E0AtanDown * q11EdgeS002G027082E0AtanDown) = N3.frac (1870740345891524976729) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G027082E0AtanDown ^ 2) = (q11EdgeS002G027082E0AtanDown * q11EdgeS002G027082E0AtanDown) := pow_two q11EdgeS002G027082E0AtanDown
  have hBridge10 : (q11EdgeS002G027082E0AtanDown ^ 2) = N3.frac (1870740345891524976729) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (6546972821958552908902177433105113341100795338371147810410668489 : Int) * (1870740345891524976729 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (12247686201493156637242407324769803145981469676714626796178377793233879233589058592481 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G027082E0AtanP3 * (q11EdgeS002G027082E0AtanDown ^ 2)) = N3.frac (12247686201493156637242407324769803145981469676714626796178377793233879233589058592481) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (12247686201493156637242407324769803145981469676714626796178377793233879233589058592481 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (12247686201493156637242407324769803145981469676714626796178377793233879233589058592481 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G027082E0AtanP3 * (q11EdgeS002G027082E0AtanDown ^ 2)) = q11EdgeS002G027082E0AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G027082E0AtanDown ^ 2) 3 q11EdgeS002G027082E0AtanP3 q11EdgeS002G027082E0AtanP4 q11EdgeS002G027082E0AtanP3_exact hBridge19
private theorem root158SharedFracBridge_08814a06f568bec0 : q11EdgeS002G027082E0AtanP5 = N3.frac (22912240720952165518464181803440677667842797841627200142627209962091533991378535616903002162755641019374649) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS002G027082E0AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G027082E0AtanP5_exact : (q11EdgeS002G027082E0AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G027082E0AtanP5 := by
  have hBridge1 : q11EdgeS002G027082E0AtanP5 = N3.frac (22912240720952165518464181803440677667842797841627200142627209962091533991378535616903002162755641019374649) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_08814a06f568bec0
  have hBridge2 : q11EdgeS002G027082E0AtanP4 = N3.frac (12247686201493156637242407324769803145981469676714626796178377793233879233589058592481) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_ad3dfecacb2a91e4
  have hBridge3 : q11EdgeS002G027082E0AtanDown = N3.frac (43252055973) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (43252055973 : Int) * (43252055973 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1870740345891524976729 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G027082E0AtanDown * q11EdgeS002G027082E0AtanDown) = N3.frac (1870740345891524976729) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G027082E0AtanDown ^ 2) = (q11EdgeS002G027082E0AtanDown * q11EdgeS002G027082E0AtanDown) := pow_two q11EdgeS002G027082E0AtanDown
  have hBridge10 : (q11EdgeS002G027082E0AtanDown ^ 2) = N3.frac (1870740345891524976729) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (12247686201493156637242407324769803145981469676714626796178377793233879233589058592481 : Int) * (1870740345891524976729 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (22912240720952165518464181803440677667842797841627200142627209962091533991378535616903002162755641019374649 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G027082E0AtanP4 * (q11EdgeS002G027082E0AtanDown ^ 2)) = N3.frac (22912240720952165518464181803440677667842797841627200142627209962091533991378535616903002162755641019374649) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (22912240720952165518464181803440677667842797841627200142627209962091533991378535616903002162755641019374649 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (22912240720952165518464181803440677667842797841627200142627209962091533991378535616903002162755641019374649 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G027082E0AtanP4 * (q11EdgeS002G027082E0AtanDown ^ 2)) = q11EdgeS002G027082E0AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G027082E0AtanDown ^ 2) 4 q11EdgeS002G027082E0AtanP4 q11EdgeS002G027082E0AtanP5 q11EdgeS002G027082E0AtanP4_exact hBridge19
private theorem root158SharedFracBridge_3b4cef0e86830ec1 : q11EdgeS002G027082E0AtanP6 = N3.frac (42862853131463937726064912883682271429506506449966464093589417005519702062986560559391571549978780693482042084825366787857543121) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS002G027082E0AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G027082E0AtanP6_exact : (q11EdgeS002G027082E0AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G027082E0AtanP6 := by
  have hBridge1 : q11EdgeS002G027082E0AtanP6 = N3.frac (42862853131463937726064912883682271429506506449966464093589417005519702062986560559391571549978780693482042084825366787857543121) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_3b4cef0e86830ec1
  have hBridge2 : q11EdgeS002G027082E0AtanP5 = N3.frac (22912240720952165518464181803440677667842797841627200142627209962091533991378535616903002162755641019374649) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_08814a06f568bec0
  have hBridge3 : q11EdgeS002G027082E0AtanDown = N3.frac (43252055973) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (43252055973 : Int) * (43252055973 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1870740345891524976729 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G027082E0AtanDown * q11EdgeS002G027082E0AtanDown) = N3.frac (1870740345891524976729) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G027082E0AtanDown ^ 2) = (q11EdgeS002G027082E0AtanDown * q11EdgeS002G027082E0AtanDown) := pow_two q11EdgeS002G027082E0AtanDown
  have hBridge10 : (q11EdgeS002G027082E0AtanDown ^ 2) = N3.frac (1870740345891524976729) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (22912240720952165518464181803440677667842797841627200142627209962091533991378535616903002162755641019374649 : Int) * (1870740345891524976729 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (42862853131463937726064912883682271429506506449966464093589417005519702062986560559391571549978780693482042084825366787857543121 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G027082E0AtanP5 * (q11EdgeS002G027082E0AtanDown ^ 2)) = N3.frac (42862853131463937726064912883682271429506506449966464093589417005519702062986560559391571549978780693482042084825366787857543121) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (42862853131463937726064912883682271429506506449966464093589417005519702062986560559391571549978780693482042084825366787857543121 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (42862853131463937726064912883682271429506506449966464093589417005519702062986560559391571549978780693482042084825366787857543121 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G027082E0AtanP5 * (q11EdgeS002G027082E0AtanDown ^ 2)) = q11EdgeS002G027082E0AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G027082E0AtanDown ^ 2) 5 q11EdgeS002G027082E0AtanP5 q11EdgeS002G027082E0AtanP6 q11EdgeS002G027082E0AtanP5_exact hBridge19
def q11EdgeS002G027082E0AtanSeries : QI := ⟨((23521071582893069945429669021626988580467058424642524034266584714934205827248749284419998338405140307135286979294990679170397651850899527633079976743082269 : Rat) / (715 * 2 ^ 507)), ((23521071583165740942221876551832915617143736904765817255646169611787426480394811226729166398870677146885654067786253083208308053328443928588324280932296419 : Rat) / (715 * 2 ^ 507))⟩
def q11EdgeS002G027082E0AtanShifted : QI := ⟨((23521071582893069945429669021626988580467058424642524034266584714934205827248749284419998338405140307135286979294990679170397651850899527633079976743082269 : Rat) / (715 * 2 ^ 507)), ((23521071583165740942221876551832915617143736904765817255646169611787426480394811226729166398870677146885654067786253083208308053328443928588324280932296419 : Rat) / (715 * 2 ^ 507))⟩
def q11EdgeS002G027082E0AtanPositive : QI := ⟨((8526977630703031264715473726333810818684174848536118857668514158641979305052846577978914693780022015541061562131463313209585156040726045463207304949652188651269790787817 : Rat) / (13637542724609375 * 2 ^ 507)), ((8526977630708232051273436355125223201885673148809853953521059330324766763488164877698724395426832850732119749286988447226578795951124831806763940249041289791505751447319 : Rat) / (13637542724609375 * 2 ^ 507))⟩
def q11EdgeS002G027082E0AtanValue : QI := ⟨((1640782534213 : Rat) / 1099511627776), ((1640782534215 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_94a397c2c5585c05 : q11EdgeS002G027082E0AtanSeries.lo = N3.frac (23521071582893069945429669021626988580467058424642524034266584714934205827248749284419998338405140307135286979294990679170397651850899527633079976743082269) (((715 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G027082E0AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_dd94cec85f3b9f49 : q11EdgeS002G027082E0AtanSeries.hi = N3.frac (23521071583165740942221876551832915617143736904765817255646169611787426480394811226729166398870677146885654067786253083208308053328443928588324280932296419) (((715 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G027082E0AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G027082E0AtanSeries_exact : atser q11EdgeS002G027082E0AtanRatio = q11EdgeS002G027082E0AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G027082E0AtanRatio q11EdgeS002G027082E0AtanDown q11EdgeS002G027082E0AtanUp q11EdgeS002G027082E0AtanH0 q11EdgeS002G027082E0AtanP6 q11EdgeS002G027082E0AtanSeries
    q11EdgeS002G027082E0AtanDown_exact q11EdgeS002G027082E0AtanUp_exact q11EdgeS002G027082E0AtanH0_exact q11EdgeS002G027082E0AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G027082E0AtanDown = N3.frac (43252055973) (549755813888) := rfl
  have hBridge5 : q11EdgeS002G027082E0AtanUp = N3.frac (86504111947) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G027082E0AtanH0 = N3.frac (138409956828137905156295663102539668375505726708697099262301729760047015613626448079491412498832657464647388579883315939) (((55 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_ed774ff18a6f0cbf
  have hBridge7 : q11EdgeS002G027082E0AtanP6 = N3.frac (42862853131463937726064912883682271429506506449966464093589417005519702062986560559391571549978780693482042084825366787857543121) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_3b4cef0e86830ec1
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt10 : (0 : Int) * 549755813888 ≤ (43252055973 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 43252055973 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS002G027082E0AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((55 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt14 : (((55 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt15 : (43252055973 : Int) * (138409956828137905156295663102539668375505726708697099262301729760047015613626448079491412498832657464647388579883315939 : Int) * (((55 * 2 ^ 429 : Nat) : Int) : Int) = (5986515199951134215183065333848196575030231673786608003195811424396273378432176073847340926772341897821265119565394162802471053647 : Int) * 549755813888 * ((55 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G027082E0AtanDown * q11EdgeS002G027082E0AtanH0) = N3.frac (5986515199951134215183065333848196575030231673786608003195811424396273378432176073847340926772341897821265119565394162802471053647) (((55 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (43252055973 : Int) * (42862853131463937726064912883682271429506506449966464093589417005519702062986560559391571549978780693482042084825366787857543121 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (1853906522804556561958745953076394442216794140741635028948824174803176203582578288861558443504116589516777040523208378238669671819753111733 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS002G027082E0AtanDown * q11EdgeS002G027082E0AtanP6) = N3.frac (1853906522804556561958745953076394442216794140741635028948824174803176203582578288861558443504116589516777040523208378238669671819753111733) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1853906522804556561958745953076394442216794140741635028948824174803176203582578288861558443504116589516777040523208378238669671819753111733 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (1853906522804556561958745953076394442216794140741635028948824174803176203582578288861558443504116589516777040523208378238669671819753111733 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS002G027082E0AtanDown * q11EdgeS002G027082E0AtanP6) / (13 : Rat)) = N3.frac (1853906522804556561958745953076394442216794140741635028948824174803176203582578288861558443504116589516777040523208378238669671819753111733) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((55 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((715 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt32 : ((5986515199951134215183065333848196575030231673786608003195811424396273378432176073847340926772341897821265119565394162802471053647 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (1853906522804556561958745953076394442216794140741635028948824174803176203582578288861558443504116589516777040523208378238669671819753111733 : Int) * ((55 * 2 ^ 429 : Nat) : Int)) * (((715 * 2 ^ 507 : Nat) : Int) : Int) = (23521071582893069945429669021626988580467058424642524034266584714934205827248749284419998338405140307135286979294990679170397651850899527633079976743082269 : Int) * ((55 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS002G027082E0AtanDown * q11EdgeS002G027082E0AtanH0) - ((q11EdgeS002G027082E0AtanDown * q11EdgeS002G027082E0AtanP6) / (13 : Rat))) = N3.frac (23521071582893069945429669021626988580467058424642524034266584714934205827248749284419998338405140307135286979294990679170397651850899527633079976743082269) (((715 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((55 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((715 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt37 : ((5986515199951134215183065333848196575030231673786608003195811424396273378432176073847340926772341897821265119565394162802471053647 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (1853906522804556561958745953076394442216794140741635028948824174803176203582578288861558443504116589516777040523208378238669671819753111733 : Int) * ((55 * 2 ^ 429 : Nat) : Int)) * (((715 * 2 ^ 507 : Nat) : Int) : Int) = (23521071582893273875147177522848804042521896828031167881622066294787390197907977633802392422016915078564072432119837524644855204772505781296980149585372899 : Int) * ((55 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS002G027082E0AtanDown * q11EdgeS002G027082E0AtanH0) + ((q11EdgeS002G027082E0AtanDown * q11EdgeS002G027082E0AtanP6) / (13 : Rat))) = N3.frac (23521071582893273875147177522848804042521896828031167881622066294787390197907977633802392422016915078564072432119837524644855204772505781296980149585372899) (((715 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((86504111947 : Int) * 549755813888 - (43252055973 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge43 : (q11EdgeS002G027082E0AtanUp - q11EdgeS002G027082E0AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((715 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((715 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt47 : ((23521071582893273875147177522848804042521896828031167881622066294787390197907977633802392422016915078564072432119837524644855204772505781296980149585372899 : Int) * 1099511627776 + (1 : Int) * ((715 * 2 ^ 507 : Nat) : Int)) * (((715 * 2 ^ 507 : Nat) : Int) : Int) = (23521071583165740942221876551832915617143736904765817255646169611787426480394811226729166398870677146885654067786253083208308053328443928588324280932296419 : Int) * ((715 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS002G027082E0AtanDown * q11EdgeS002G027082E0AtanH0) + ((q11EdgeS002G027082E0AtanDown * q11EdgeS002G027082E0AtanP6) / (13 : Rat))) + (q11EdgeS002G027082E0AtanUp - q11EdgeS002G027082E0AtanDown)) = N3.frac (23521071583165740942221876551832915617143736904765817255646169611787426480394811226729166398870677146885654067786253083208308053328443928588324280932296419) (((715 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS002G027082E0AtanSeries.lo = N3.frac (23521071582893069945429669021626988580467058424642524034266584714934205827248749284419998338405140307135286979294990679170397651850899527633079976743082269) (((715 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_94a397c2c5585c05
  have hBridge52 : q11EdgeS002G027082E0AtanSeries.hi = N3.frac (23521071583165740942221876551832915617143736904765817255646169611787426480394811226729166398870677146885654067786253083208308053328443928588324280932296419) (((715 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_dd94cec85f3b9f49
  have hInt53 : (((715 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt54 : (((715 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt55 : (23521071582893069945429669021626988580467058424642524034266584714934205827248749284419998338405140307135286979294990679170397651850899527633079976743082269 : Int) * ((715 * 2 ^ 507 : Nat) : Int) = (23521071582893069945429669021626988580467058424642524034266584714934205827248749284419998338405140307135286979294990679170397651850899527633079976743082269 : Int) * ((715 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS002G027082E0AtanDown * q11EdgeS002G027082E0AtanH0) - ((q11EdgeS002G027082E0AtanDown * q11EdgeS002G027082E0AtanP6) / (13 : Rat))) = q11EdgeS002G027082E0AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((715 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt58 : (((715 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt59 : (23521071583165740942221876551832915617143736904765817255646169611787426480394811226729166398870677146885654067786253083208308053328443928588324280932296419 : Int) * ((715 * 2 ^ 507 : Nat) : Int) = (23521071583165740942221876551832915617143736904765817255646169611787426480394811226729166398870677146885654067786253083208308053328443928588324280932296419 : Int) * ((715 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS002G027082E0AtanDown * q11EdgeS002G027082E0AtanH0) + ((q11EdgeS002G027082E0AtanDown * q11EdgeS002G027082E0AtanP6) / (13 : Rat))) + (q11EdgeS002G027082E0AtanUp - q11EdgeS002G027082E0AtanDown)) = q11EdgeS002G027082E0AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_c1ae2122a680c969 : q11EdgeS002G027082E0AtanShifted.lo = N3.frac (23521071582893069945429669021626988580467058424642524034266584714934205827248749284419998338405140307135286979294990679170397651850899527633079976743082269) (((715 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G027082E0AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_9278232985c8f274 : q11EdgeS002G027082E0AtanShifted.hi = N3.frac (23521071583165740942221876551832915617143736904765817255646169611787426480394811226729166398870677146885654067786253083208308053328443928588324280932296419) (((715 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G027082E0AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G027082E0AtanShifted_exact : atanS q11EdgeS002G027082E0AtanReduced = q11EdgeS002G027082E0AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G027082E0AtanReduced q11EdgeS002G027082E0AtanRatio q11EdgeS002G027082E0AtanIndex q11EdgeS002G027082E0AtanSeries q11EdgeS002G027082E0AtanShifted
    q11EdgeS002G027082E0AtanIndex_exact q11EdgeS002G027082E0AtanRatio_exact q11EdgeS002G027082E0AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G027082E0AtanSeries.lo = N3.frac (23521071582893069945429669021626988580467058424642524034266584714934205827248749284419998338405140307135286979294990679170397651850899527633079976743082269) (((715 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_94a397c2c5585c05
  have hBridge5 : q11EdgeS002G027082E0AtanSeries.hi = N3.frac (23521071583165740942221876551832915617143736904765817255646169611787426480394811226729166398870677146885654067786253083208308053328443928588324280932296419) (((715 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_dd94cec85f3b9f49
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((715 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt8 : (((715 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt9 : ((0 : Int) * ((715 * 2 ^ 507 : Nat) : Int) + (23521071582893069945429669021626988580467058424642524034266584714934205827248749284419998338405140307135286979294990679170397651850899527633079976743082269 : Int) * 1) * (((715 * 2 ^ 507 : Nat) : Int) : Int) = (23521071582893069945429669021626988580467058424642524034266584714934205827248749284419998338405140307135286979294990679170397651850899527633079976743082269 : Int) * 1 * ((715 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS002G027082E0AtanSeries.lo) = N3.frac (23521071582893069945429669021626988580467058424642524034266584714934205827248749284419998338405140307135286979294990679170397651850899527633079976743082269) (((715 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((715 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt13 : (((715 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt14 : ((0 : Int) * ((715 * 2 ^ 507 : Nat) : Int) + (23521071583165740942221876551832915617143736904765817255646169611787426480394811226729166398870677146885654067786253083208308053328443928588324280932296419 : Int) * 1) * (((715 * 2 ^ 507 : Nat) : Int) : Int) = (23521071583165740942221876551832915617143736904765817255646169611787426480394811226729166398870677146885654067786253083208308053328443928588324280932296419 : Int) * 1 * ((715 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS002G027082E0AtanSeries.hi) = N3.frac (23521071583165740942221876551832915617143736904765817255646169611787426480394811226729166398870677146885654067786253083208308053328443928588324280932296419) (((715 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS002G027082E0AtanShifted.lo = N3.frac (23521071582893069945429669021626988580467058424642524034266584714934205827248749284419998338405140307135286979294990679170397651850899527633079976743082269) (((715 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_c1ae2122a680c969
  have hBridge17 : q11EdgeS002G027082E0AtanShifted.hi = N3.frac (23521071583165740942221876551832915617143736904765817255646169611787426480394811226729166398870677146885654067786253083208308053328443928588324280932296419) (((715 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_9278232985c8f274
  have hInt18 : (((715 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt19 : (((715 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt20 : (23521071582893069945429669021626988580467058424642524034266584714934205827248749284419998338405140307135286979294990679170397651850899527633079976743082269 : Int) * ((715 * 2 ^ 507 : Nat) : Int) = (23521071582893069945429669021626988580467058424642524034266584714934205827248749284419998338405140307135286979294990679170397651850899527633079976743082269 : Int) * ((715 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS002G027082E0AtanSeries.lo) = q11EdgeS002G027082E0AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((715 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt23 : (((715 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt24 : (23521071583165740942221876551832915617143736904765817255646169611787426480394811226729166398870677146885654067786253083208308053328443928588324280932296419 : Int) * ((715 * 2 ^ 507 : Nat) : Int) = (23521071583165740942221876551832915617143736904765817255646169611787426480394811226729166398870677146885654067786253083208308053328443928588324280932296419 : Int) * ((715 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS002G027082E0AtanSeries.hi) = q11EdgeS002G027082E0AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS002G027082E0AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_9234808e4ef3c66f : q11EdgeS002G027082E0AtanPositive.lo = N3.frac (8526977630703031264715473726333810818684174848536118857668514158641979305052846577978914693780022015541061562131463313209585156040726045463207304949652188651269790787817) (((13637542724609375 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G027082E0AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_665f478762463e39 : q11EdgeS002G027082E0AtanPositive.hi = N3.frac (8526977630708232051273436355125223201885673148809853953521059330324766763488164877698724395426832850732119749286988447226578795951124831806763940249041289791505751447319) (((13637542724609375 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G027082E0AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G027082E0AtanPositive_exact : atanP q11EdgeS002G027082E0AtanMagnitude = q11EdgeS002G027082E0AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G027082E0AtanMagnitude q11EdgeS002G027082E0AtanReduced q11EdgeS002G027082E0AtanShifted q11EdgeS002G027082E0AtanPositive
    q11EdgeS002G027082E0AtanReduced_exact q11EdgeS002G027082E0AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G027082E0AtanMagnitude = N3.frac (12026871290021308214489) (946214477550000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (946214477550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 946214477549999999999 rfl
  have hInt7 : (1 : Int) * 946214477550000000000 < (12026871290021308214489 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11080656812471308214488 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G027082E0AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G027082E0AtanShifted.lo = N3.frac (23521071582893069945429669021626988580467058424642524034266584714934205827248749284419998338405140307135286979294990679170397651850899527633079976743082269) (((715 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_c1ae2122a680c969
  have hBridge24 : q11EdgeS002G027082E0AtanShifted.hi = N3.frac (23521071583165740942221876551832915617143736904765817255646169611787426480394811226729166398870677146885654067786253083208308053328443928588324280932296419) (((715 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_9278232985c8f274
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((715 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt32 : (((13637542724609375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13637542724609375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt33 : ((157079632679489661923 : Int) * ((715 * 2 ^ 507 : Nat) : Int) - (23521071583165740942221876551832915617143736904765817255646169611787426480394811226729166398870677146885654067786253083208308053328443928588324280932296419 : Int) * 100000000000000000000) * (((13637542724609375 * 2 ^ 507 : Nat) : Int) : Int) = (8526977630703031264715473726333810818684174848536118857668514158641979305052846577978914693780022015541061562131463313209585156040726045463207304949652188651269790787817 : Int) * 100000000000000000000 * ((715 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G027082E0AtanShifted.hi) = N3.frac (8526977630703031264715473726333810818684174848536118857668514158641979305052846577978914693780022015541061562131463313209585156040726045463207304949652188651269790787817) (((13637542724609375 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((715 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt42 : (((13637542724609375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13637542724609375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt43 : ((314159265358979323847 : Int) * ((715 * 2 ^ 507 : Nat) : Int) - (23521071582893069945429669021626988580467058424642524034266584714934205827248749284419998338405140307135286979294990679170397651850899527633079976743082269 : Int) * 200000000000000000000) * (((13637542724609375 * 2 ^ 507 : Nat) : Int) : Int) = (8526977630708232051273436355125223201885673148809853953521059330324766763488164877698724395426832850732119749286988447226578795951124831806763940249041289791505751447319 : Int) * 200000000000000000000 * ((715 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G027082E0AtanShifted.lo) = N3.frac (8526977630708232051273436355125223201885673148809853953521059330324766763488164877698724395426832850732119749286988447226578795951124831806763940249041289791505751447319) (((13637542724609375 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G027082E0AtanPositive.lo = N3.frac (8526977630703031264715473726333810818684174848536118857668514158641979305052846577978914693780022015541061562131463313209585156040726045463207304949652188651269790787817) (((13637542724609375 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_9234808e4ef3c66f
  have hBridge46 : q11EdgeS002G027082E0AtanPositive.hi = N3.frac (8526977630708232051273436355125223201885673148809853953521059330324766763488164877698724395426832850732119749286988447226578795951124831806763940249041289791505751447319) (((13637542724609375 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_665f478762463e39
  have hInt47 : (((13637542724609375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13637542724609375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt48 : (((13637542724609375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13637542724609375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt49 : (8526977630703031264715473726333810818684174848536118857668514158641979305052846577978914693780022015541061562131463313209585156040726045463207304949652188651269790787817 : Int) * ((13637542724609375 * 2 ^ 507 : Nat) : Int) = (8526977630703031264715473726333810818684174848536118857668514158641979305052846577978914693780022015541061562131463313209585156040726045463207304949652188651269790787817 : Int) * ((13637542724609375 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G027082E0AtanShifted.hi) = q11EdgeS002G027082E0AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((13637542724609375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13637542724609375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt52 : (((13637542724609375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13637542724609375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt53 : (8526977630708232051273436355125223201885673148809853953521059330324766763488164877698724395426832850732119749286988447226578795951124831806763940249041289791505751447319 : Int) * ((13637542724609375 * 2 ^ 507 : Nat) : Int) = (8526977630708232051273436355125223201885673148809853953521059330324766763488164877698724395426832850732119749286988447226578795951124831806763940249041289791505751447319 : Int) * ((13637542724609375 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G027082E0AtanShifted.lo) = q11EdgeS002G027082E0AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G027082E0AtanValue_exact : atanI q11EdgeS002G027082E0AtanArgument = q11EdgeS002G027082E0AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G027082E0AtanArgument q11EdgeS002G027082E0AtanMagnitude q11EdgeS002G027082E0AtanPositive q11EdgeS002G027082E0AtanValue
    q11EdgeS002G027082E0AtanMagnitude_exact q11EdgeS002G027082E0AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G027082E0AtanArgument = N3.frac (12026871290021308214489) (946214477550000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (946214477550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 946214477549999999999 rfl
  have hInt7 : (0 : Int) * 946214477550000000000 ≤ (12026871290021308214489 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12026871290021308214489 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G027082E0AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G027082E0AtanPositive.lo = N3.frac (8526977630703031264715473726333810818684174848536118857668514158641979305052846577978914693780022015541061562131463313209585156040726045463207304949652188651269790787817) (((13637542724609375 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_9234808e4ef3c66f
  have hBridge10 : q11EdgeS002G027082E0AtanPositive.hi = N3.frac (8526977630708232051273436355125223201885673148809853953521059330324766763488164877698724395426832850732119749286988447226578795951124831806763940249041289791505751447319) (((13637542724609375 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_665f478762463e39
  have hInt11 : 0 < ((13637542724609375 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 13637542724609375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt12 : (1640782534213 : Int) * ((13637542724609375 * 2 ^ 507 : Nat) : Int) ≤ (8526977630703031264715473726333810818684174848536118857668514158641979305052846577978914693780022015541061562131463313209585156040726045463207304949652188651269790787817 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 4088612167901786047071805164633130358132108745447653851303398454695196083145759441799969805093487875750313610849706084271804318033576943680170929363481678447639099604992 rfl
  have hInt13 : (8526977630703031264715473726333810818684174848536118857668514158641979305052846577978914693780022015541061562131463313209585156040726045463207304949652188651269790787817 : Int) * 1099511627776 < ((1640782534213 : Int)+1) * ((13637542724609375 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1625436378596606133249070404780281247910125294886309343229202444203084347589939549268238485953927828260633603874916598276023656649792333744462608786918321552360900395007 rfl
  have hBridge14 : (rdn q11EdgeS002G027082E0AtanPositive.lo) = N3.frac (1640782534213) 1099511627776 := root129_rdn_cert (1640782534213 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((13637542724609375 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 13637542724609375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt16 : ((1640782534215 : Int)-1) * ((13637542724609375 * 2 ^ 507 : Nat) : Int) < (8526977630708232051273436355125223201885673148809853953521059330324766763488164877698724395426832850732119749286988447226578795951124831806763940249041289791505751447319 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 4092888915464424023372802619182593088161576325365018846281817101051681386018670221373650754120523491042461771230310065445744705249002913532429084307420431907781601132543 rfl
  have hInt17 : (8526977630708232051273436355125223201885673148809853953521059330324766763488164877698724395426832850732119749286988447226578795951124831806763940249041289791505751447319 : Int) * 1099511627776 ≤ (1640782534215 : Int) * ((13637542724609375 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1621159631033968156948072950230818517880657714968944348250783797846599044717028769694557536926892212968485443494312617102083269434366363892204453842979568092218398867456 rfl
  have hBridge18 : (rup q11EdgeS002G027082E0AtanPositive.hi) = N3.frac (1640782534215) 1099511627776 := root129_rup_cert (1640782534215 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G027082E0AtanValue.lo = N3.frac (1640782534213) (1099511627776) := rfl
  have hBridge20 : q11EdgeS002G027082E0AtanValue.hi = N3.frac (1640782534215) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1640782534213 : Int) * 1099511627776 = (1640782534213 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G027082E0AtanPositive.lo) = q11EdgeS002G027082E0AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1640782534215 : Int) * 1099511627776 = (1640782534215 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G027082E0AtanPositive.hi) = q11EdgeS002G027082E0AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G027082E0 : EV := ⟨⟨((-22615938687 : Rat) / 1099511627776), ((-22615938341 : Rat) / 1099511627776)⟩, ⟨((1921913094051 : Rat) / 2199023255552), ((480478273585 : Rat) / 549755813888)⟩, ⟨((1640782534213 : Rat) / 1099511627776), ((1640782534215 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS002G027082E0AtU_exact : edge q11EdgeS002G027082E0U q11EdgeS002G027082Y = q11EdgeS002G027082E0 := by
  refine q11Edge082_exact q11EdgeS002G027082E0U q11EdgeS002G027082Y q11EdgeS002G027082E0LogArgument q11EdgeS002G027082E0AtanArgument q11EdgeS002G027082E0LogValue q11EdgeS002G027082E0AtanValue q11EdgeS002G027082E0
    q11EdgeS002G027082E0LogArgument_exact q11EdgeS002G027082E0AtanArgument_exact q11EdgeS002G027082E0LogValue_exact q11EdgeS002G027082E0AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G027082E0U = N3.frac (12026871290021308214489) (5034145872028573805000) := rfl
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
  have hInt18 : (0 : Int) * 5034145872028573805000 ≤ (12026871290021308214489 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12026871290021308214489 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G027082E0U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1006829174405714761 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1006829174405714760 rfl
  have hInt22 : (0 : Int) * 1006829174405714761 ≤ (189242895510000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 189242895510000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G027082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G027082E0LogValue.lo = N3.frac (1921913094051) (1099511627776) := rfl
  have hBridge25 : q11EdgeS002G027082E0LogValue.hi = N3.frac (480478273585) (274877906944) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1921913094051 : Int) * (2199023255552 : Int) = (1921913094051 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G027082E0LogValue.lo) = N3.frac (1921913094051) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (480478273585 : Int) * (549755813888 : Int) = (480478273585 : Int) * 2 * 274877906944 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G027082E0LogValue.hi) = N3.frac (480478273585) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G027082E0AtanValue.lo = N3.frac (1640782534213) (1099511627776) := rfl
  have hBridge37 : q11EdgeS002G027082E0AtanValue.hi = N3.frac (1640782534215) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1921913094051 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-277110161501 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G027082E0LogValue.lo) - (1 : Rat)) = N3.frac (-277110161501) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5034145872028573805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (11070203844431936343038608015360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (12026871290021308214489 : Int) * (-277110161501 : Int) * (11070203844431936343038608015360000 : Int) = (-3332768245529544929048344738187989 : Int) * 5034145872028573805000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS002G027082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G027082E0LogValue.lo) - (1 : Rat))) = N3.frac (-3332768245529544929048344738187989) (11070203844431936343038608015360000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1006829174405714761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (8648596753462450267998912512 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (189242895510000000 : Int) * (1640782534213 : Int) * (8648596753462450267998912512 : Int) = (2425831544349248117840859375 : Int) * 1006829174405714761 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS002G027082Y * q11EdgeS002G027082E0AtanValue.lo) = N3.frac (2425831544349248117840859375) (8648596753462450267998912512) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (11070203844431936343038608015360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (8648596753462450267998912512 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (11070203844431936343038608015360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-3332768245529544929048344738187989 : Int) * 8648596753462450267998912512 + (2425831544349248117840859375 : Int) * 11070203844431936343038608015360000) * (11070203844431936343038608015360000 : Int) = (-227703868762507338212044738187989 : Int) * 11070203844431936343038608015360000 * 8648596753462450267998912512 := rfl
  have hBridge57 : ((q11EdgeS002G027082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G027082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS002G027082Y * q11EdgeS002G027082E0AtanValue.lo)) = N3.frac (-227703868762507338212044738187989) (11070203844431936343038608015360000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((480478273585 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-69277540303 : Int) * 549755813888 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G027082E0LogValue.hi) - (1 : Rat)) = N3.frac (-69277540303) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5034145872028573805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (2767550961107984085759652003840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (12026871290021308214489 : Int) * (-69277540303 : Int) * (2767550961107984085759652003840000 : Int) = (-833192060513444781558046666050167 : Int) * 5034145872028573805000 * 549755813888 := rfl
  have hBridge67 : (q11EdgeS002G027082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G027082E0LogValue.hi) - (1 : Rat))) = N3.frac (-833192060513444781558046666050167) (2767550961107984085759652003840000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1006829174405714761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (8648596753462450267998912512 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (189242895510000000 : Int) * (1640782534215 : Int) * (8648596753462450267998912512 : Int) = (2425831544352205038083203125 : Int) * 1006829174405714761 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS002G027082Y * q11EdgeS002G027082E0AtanValue.hi) = N3.frac (2425831544352205038083203125) (8648596753462450267998912512) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (2767550961107984085759652003840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (8648596753462450267998912512 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (2767550961107984085759652003840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-833192060513444781558046666050167 : Int) * 8648596753462450267998912512 + (2425831544352205038083203125 : Int) * 2767550961107984085759652003840000) * (2767550961107984085759652003840000 : Int) = (-56925966320739169371421666050167 : Int) * 2767550961107984085759652003840000 * 8648596753462450267998912512 := rfl
  have hBridge77 : ((q11EdgeS002G027082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G027082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS002G027082Y * q11EdgeS002G027082E0AtanValue.hi)) = N3.frac (-56925966320739169371421666050167) (2767550961107984085759652003840000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (11070203844431936343038608015360000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-22615938687 : Int) * 11070203844431936343038608015360000 ≤ (-227703868762507338212044738187989 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4307236482177882614796980150337536 rfl
  have hInt80 : (-227703868762507338212044738187989 : Int) * 1099511627776 < ((-22615938687 : Int)+1) * 11070203844431936343038608015360000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6762967362254053728241627865022463 rfl
  have hBridge81 : (rdn ((q11EdgeS002G027082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G027082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS002G027082Y * q11EdgeS002G027082E0AtanValue.lo))) = N3.frac (-22615938687) 1099511627776 := root129_rdn_cert (-22615938687 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (2767550961107984085759652003840000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-22615938341 : Int)-1) * 2767550961107984085759652003840000 < (-56925966320739169371421666050167 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2723330264363531176129192586641407 rfl
  have hInt84 : (-56925966320739169371421666050167 : Int) * 1099511627776 ≤ (-22615938341 : Int) * 2767550961107984085759652003840000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 44220696744452909630459417198592 rfl
  have hBridge85 : (rup ((q11EdgeS002G027082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G027082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS002G027082Y * q11EdgeS002G027082E0AtanValue.hi))) = N3.frac (-22615938341) 1099511627776 := root129_rup_cert (-22615938341 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G027082E0.g.lo = N3.frac (-22615938687) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-22615938687 : Int) * 1099511627776 = (-22615938687 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G027082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G027082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS002G027082Y * q11EdgeS002G027082E0AtanValue.lo))) = q11EdgeS002G027082E0.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G027082E0.g.hi = N3.frac (-22615938341) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-22615938341 : Int) * 1099511627776 = (-22615938341 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G027082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G027082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS002G027082Y * q11EdgeS002G027082E0AtanValue.hi))) = q11EdgeS002G027082E0.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G027082E0.l.lo = N3.frac (1921913094051) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1921913094051 : Int) * 2199023255552 = (1921913094051 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G027082E0LogValue.lo) = q11EdgeS002G027082E0.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G027082E0.l.hi = N3.frac (480478273585) (549755813888) := rfl
  have hInt102 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (480478273585 : Int) * 549755813888 = (480478273585 : Int) * 549755813888 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G027082E0LogValue.hi) = q11EdgeS002G027082E0.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G027082E0.a.lo = N3.frac (1640782534213) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1640782534213 : Int) * 1099511627776 = (1640782534213 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS002G027082E0AtanValue.lo = q11EdgeS002G027082E0.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G027082E0.a.hi = N3.frac (1640782534215) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1640782534215 : Int) * 1099511627776 = (1640782534215 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS002G027082E0AtanValue.hi = q11EdgeS002G027082E0.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G027082E0_exact : edge (q11EdgeS002G027082X) q11EdgeS002G027082Y = q11EdgeS002G027082E0 := by
  rw [q11EdgeS002G027082E0U_exact]
  exact q11EdgeS002G027082E0AtU_exact

end Li2Lean.P0.Q11Data
end
