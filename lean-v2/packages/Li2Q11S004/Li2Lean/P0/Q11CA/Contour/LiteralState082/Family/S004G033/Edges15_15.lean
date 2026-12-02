/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S004G033.Coordinates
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
def q11EdgeS004G033082E2U : Rat := ((-82529176025870112919 : Rat) / 409946365931480845000)
def q11EdgeS004G033082E2LogArgument : Rat := ((166504342264658647725289562230441810700561 : Rat) / 168056022940427598817413414601914025000000)
def q11EdgeS004G033082E2AtanArgument : Rat := ((-82529176025870112919 : Rat) / 399616412787500000000)
theorem q11EdgeS004G033082E2U_exact : q11EdgeS004G033082X - 2 = q11EdgeS004G033082E2U := by
  have hBridge1 : q11EdgeS004G033082X = N3.frac (737363555837091577081) (409946365931480845000) := rfl
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt3 : (409946365931480845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (409946365931480845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((737363555837091577081 : Int) * 1 - (2 : Int) * 409946365931480845000) * (409946365931480845000 : Int) = (-82529176025870112919 : Int) * 409946365931480845000 * 1 := rfl
  have hBridge7 : (q11EdgeS004G033082X - (2 : Rat)) = N3.frac (-82529176025870112919) (409946365931480845000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS004G033082E2U = N3.frac (-82529176025870112919) (409946365931480845000) := rfl
  have hInt9 : (409946365931480845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (409946365931480845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (-82529176025870112919 : Int) * 409946365931480845000 = (-82529176025870112919 : Int) * 409946365931480845000 := rfl
  have hBridge12 : (q11EdgeS004G033082X - (2 : Rat)) = q11EdgeS004G033082E2U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS004G033082E2LogArgument_exact : q11EdgeS004G033082E2U ^ 2 + q11EdgeS004G033082Y ^ 2 = q11EdgeS004G033082E2LogArgument := by
  have hBridge1 : q11EdgeS004G033082E2U = N3.frac (-82529176025870112919) (409946365931480845000) := rfl
  have hInt2 : (409946365931480845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (409946365931480845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (168056022940427598817413414601914025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-82529176025870112919 : Int) * (-82529176025870112919 : Int) * (168056022940427598817413414601914025000000 : Int) = (6811064895509054205133312230441810700561 : Int) * 409946365931480845000 * 409946365931480845000 := rfl
  have hBridge6 : (q11EdgeS004G033082E2U * q11EdgeS004G033082E2U) = N3.frac (6811064895509054205133312230441810700561) (168056022940427598817413414601914025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G033082E2U ^ 2) = (q11EdgeS004G033082E2U * q11EdgeS004G033082E2U) := pow_two q11EdgeS004G033082E2U
  have hBridge8 : (q11EdgeS004G033082E2U ^ 2) = N3.frac (6811064895509054205133312230441810700561) (168056022940427598817413414601914025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G033082Y = N3.frac (79923282557500000) (81989273186296169) := rfl
  have hInt10 : (81989273186296169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (81989273186296169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6722240917617103952696536584076561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (79923282557500000 : Int) * (79923282557500000 : Int) * (6722240917617103952696536584076561 : Int) = (6387731094765983740806250000000000 : Int) * 81989273186296169 * 81989273186296169 := rfl
  have hBridge14 : (q11EdgeS004G033082Y * q11EdgeS004G033082Y) = N3.frac (6387731094765983740806250000000000) (6722240917617103952696536584076561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS004G033082Y ^ 2) = (q11EdgeS004G033082Y * q11EdgeS004G033082Y) := pow_two q11EdgeS004G033082Y
  have hBridge16 : (q11EdgeS004G033082Y ^ 2) = N3.frac (6387731094765983740806250000000000) (6722240917617103952696536584076561) := hBridge15.trans hBridge14
  have hInt17 : (168056022940427598817413414601914025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (6722240917617103952696536584076561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (168056022940427598817413414601914025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((6811064895509054205133312230441810700561 : Int) * 6722240917617103952696536584076561 + (6387731094765983740806250000000000 : Int) * 168056022940427598817413414601914025000000) * (168056022940427598817413414601914025000000 : Int) = (166504342264658647725289562230441810700561 : Int) * 168056022940427598817413414601914025000000 * 6722240917617103952696536584076561 := rfl
  have hBridge21 : ((q11EdgeS004G033082E2U ^ 2) + (q11EdgeS004G033082Y ^ 2)) = N3.frac (166504342264658647725289562230441810700561) (168056022940427598817413414601914025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G033082E2LogArgument = N3.frac (166504342264658647725289562230441810700561) (168056022940427598817413414601914025000000) := rfl
  have hInt23 : (168056022940427598817413414601914025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (168056022940427598817413414601914025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (166504342264658647725289562230441810700561 : Int) * 168056022940427598817413414601914025000000 = (166504342264658647725289562230441810700561 : Int) * 168056022940427598817413414601914025000000 := rfl
  have hBridge26 : ((q11EdgeS004G033082E2U ^ 2) + (q11EdgeS004G033082Y ^ 2)) = q11EdgeS004G033082E2LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G033082E2AtanArgument_exact : q11EdgeS004G033082E2U / q11EdgeS004G033082Y = q11EdgeS004G033082E2AtanArgument := by
  have hBridge1 : q11EdgeS004G033082E2U = N3.frac (-82529176025870112919) (409946365931480845000) := rfl
  have hBridge2 : q11EdgeS004G033082Y = N3.frac (79923282557500000) (81989273186296169) := rfl
  have hInt3 : (409946365931480845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (81989273186296169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (399616412787500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (79923282557500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-82529176025870112919 : Int) * 81989273186296169 * (399616412787500000000 : Int) = (-82529176025870112919 : Int) * 409946365931480845000 * (79923282557500000 : Int) := rfl
  have hBridge8 : (q11EdgeS004G033082E2U / q11EdgeS004G033082Y) = N3.frac (-82529176025870112919) (399616412787500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G033082E2AtanArgument = N3.frac (-82529176025870112919) (399616412787500000000) := rfl
  have hInt10 : (399616412787500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (399616412787500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (-82529176025870112919 : Int) * 399616412787500000000 = (-82529176025870112919 : Int) * 399616412787500000000 := rfl
  have hBridge13 : (q11EdgeS004G033082E2U / q11EdgeS004G033082Y) = q11EdgeS004G033082E2AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G033082E2LogK : Int := 0
def q11EdgeS004G033082E2LogDown : Rat := ((1089359709887 : Rat) / 1099511627776)
def q11EdgeS004G033082E2LogUp : Rat := ((17021245467 : Rat) / 17179869184)
def q11EdgeS004G033082E2LogY : Rat := ((-10151917889 : Rat) / 2188871337663)
theorem q11EdgeS004G033082E2LogK_exact : logRed q11EdgeS004G033082E2LogArgument = q11EdgeS004G033082E2LogK := by
  have hBridge1 : q11EdgeS004G033082E2LogArgument = N3.frac (166504342264658647725289562230441810700561) (168056022940427598817413414601914025000000) := rfl
  have hInt2 : (168056022940427598817413414601914025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (26156935683317024740677996478104901357041 : Int) * 166504342264658647725289562230441810700561 + (-25915425674172504626672475643559061569432 : Int) * 168056022940427598817413414601914025000000 = 1 := rfl
  have hBridge4 : q11EdgeS004G033082E2LogArgument.num = (166504342264658647725289562230441810700561 : Int) ∧ q11EdgeS004G033082E2LogArgument.den = (168056022940427598817413414601914025000000 : Nat) := N3.canonical hInt2 (26156935683317024740677996478104901357041) (-25915425674172504626672475643559061569432) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 136 ≤ 166504342264658647725289562230441810700561 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (166504342264658647725289562230441810700561 : Nat) < 2 ^ (136 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 166504342264658647725289562230441810700561 = 136 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 136 ≤ 168056022940427598817413414601914025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (168056022940427598817413414601914025000000 : Nat) < 2 ^ (136 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 168056022940427598817413414601914025000000 = 136 := N3.log2 hInt8 hInt9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : 0 ≤ (0 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hInt13 : ((2 : Int) ^ 0) = 1 := rfl
  have hBridge14 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (0 : Int) = (1 : Rat) := hBridge14
  have hBridge16 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge15.trans hBridge11
  have hInt17 : (168056022940427598817413414601914025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (168056022940427598817413414601914025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (166504342264658647725289562230441810700561 : Int) * 1 * (168056022940427598817413414601914025000000 : Int) = (166504342264658647725289562230441810700561 : Int) * 168056022940427598817413414601914025000000 * (1 : Int) := rfl
  have hBridge22 : (q11EdgeS004G033082E2LogArgument / pow2z (0 : Int)) = N3.frac (166504342264658647725289562230441810700561) (168056022940427598817413414601914025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (168056022940427598817413414601914025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 168056022940427598817413414601914024999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (166504342264658647725289562230441810700561 : Int) * 3 ≤ (4 : Int) * 168056022940427598817413414601914025000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 172711064967734452093784971716330667898317 rfl
  have hBridge42 : (q11EdgeS004G033082E2LogArgument / pow2z (0 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (168056022940427598817413414601914025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 168056022940427598817413414601914024999999 rfl
  have hInt45 : (2 : Int) * 168056022940427598817413414601914025000000 ≤ (166504342264658647725289562230441810700561 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 163400980913120745541041857487497382101683 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS004G033082E2LogArgument / pow2z (0 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (136 : Int) - 136 = 0 := rfl
  have he : (Nat.log2 q11EdgeS004G033082E2LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G033082E2LogArgument.den : Int) = 0 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 166504342264658647725289562230441810700561 : Int) - (Nat.log2 168056022940427598817413414601914025000000 : Int)) = 0
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS004G033082E2LogArgument (0) he hBridge42 hBridge46
theorem q11EdgeS004G033082E2LogDown_exact : rdn (q11EdgeS004G033082E2LogArgument / pow2z q11EdgeS004G033082E2LogK) = q11EdgeS004G033082E2LogDown := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt2 : 0 ≤ (0 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hInt3 : ((2 : Int) ^ 0) = 1 := rfl
  have hBridge4 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (0 : Int) = (1 : Rat) := hBridge4
  have hBridge6 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G033082E2LogK = pow2z (0 : Int) := by simp only [q11EdgeS004G033082E2LogK]
  have hBridge8 : pow2z q11EdgeS004G033082E2LogK = N3.frac (1) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G033082E2LogArgument = N3.frac (166504342264658647725289562230441810700561) (168056022940427598817413414601914025000000) := rfl
  have hInt10 : (168056022940427598817413414601914025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (168056022940427598817413414601914025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (166504342264658647725289562230441810700561 : Int) * 1 * (168056022940427598817413414601914025000000 : Int) = (166504342264658647725289562230441810700561 : Int) * 168056022940427598817413414601914025000000 * (1 : Int) := rfl
  have hBridge15 : (q11EdgeS004G033082E2LogArgument / pow2z q11EdgeS004G033082E2LogK) = N3.frac (166504342264658647725289562230441810700561) (168056022940427598817413414601914025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (168056022940427598817413414601914025000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1089359709887 : Int) * 168056022940427598817413414601914025000000 ≤ (166504342264658647725289562230441810700561 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 39838225962584634452412634106214851382336 rfl
  have hInt18 : (166504342264658647725289562230441810700561 : Int) * 1099511627776 < ((1089359709887 : Int)+1) * 168056022940427598817413414601914025000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 128217796977842964365000780495699173617663 rfl
  have hBridge19 : (rdn (q11EdgeS004G033082E2LogArgument / pow2z q11EdgeS004G033082E2LogK)) = N3.frac (1089359709887) 1099511627776 := root129_rdn_cert (1089359709887 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G033082E2LogDown = N3.frac (1089359709887) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1089359709887 : Int) * 1099511627776 = (1089359709887 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS004G033082E2LogArgument / pow2z q11EdgeS004G033082E2LogK)) = q11EdgeS004G033082E2LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G033082E2LogUp_exact : rup (q11EdgeS004G033082E2LogArgument / pow2z q11EdgeS004G033082E2LogK) = q11EdgeS004G033082E2LogUp := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt2 : 0 ≤ (0 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hInt3 : ((2 : Int) ^ 0) = 1 := rfl
  have hBridge4 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (0 : Int) = (1 : Rat) := hBridge4
  have hBridge6 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G033082E2LogK = pow2z (0 : Int) := by simp only [q11EdgeS004G033082E2LogK]
  have hBridge8 : pow2z q11EdgeS004G033082E2LogK = N3.frac (1) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G033082E2LogArgument = N3.frac (166504342264658647725289562230441810700561) (168056022940427598817413414601914025000000) := rfl
  have hInt10 : (168056022940427598817413414601914025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (168056022940427598817413414601914025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (166504342264658647725289562230441810700561 : Int) * 1 * (168056022940427598817413414601914025000000 : Int) = (166504342264658647725289562230441810700561 : Int) * 168056022940427598817413414601914025000000 * (1 : Int) := rfl
  have hBridge15 : (q11EdgeS004G033082E2LogArgument / pow2z q11EdgeS004G033082E2LogK) = N3.frac (166504342264658647725289562230441810700561) (168056022940427598817413414601914025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (168056022940427598817413414601914025000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1089359709888 : Int)-1) * 168056022940427598817413414601914025000000 < (166504342264658647725289562230441810700561 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 39838225962584634452412634106214851382335 rfl
  have hInt18 : (166504342264658647725289562230441810700561 : Int) * 1099511627776 ≤ (1089359709888 : Int) * 168056022940427598817413414601914025000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 128217796977842964365000780495699173617664 rfl
  have hBridge19 : (rup (q11EdgeS004G033082E2LogArgument / pow2z q11EdgeS004G033082E2LogK)) = N3.frac (1089359709888) 1099511627776 := root129_rup_cert (1089359709888 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G033082E2LogUp = N3.frac (17021245467) (17179869184) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1089359709888 : Int) * 17179869184 = (17021245467 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS004G033082E2LogArgument / pow2z q11EdgeS004G033082E2LogK)) = q11EdgeS004G033082E2LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G033082E2LogY_exact : logCoordinate q11EdgeS004G033082E2LogDown = q11EdgeS004G033082E2LogY := by
  have hBridge1 : q11EdgeS004G033082E2LogDown = N3.frac (1089359709887) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1089359709887 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-10151917889 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS004G033082E2LogDown - (1 : Rat)) = N3.frac (-10151917889) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1089359709887 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2188871337663 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS004G033082E2LogDown + (1 : Rat)) = N3.frac (2188871337663) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2188871337663 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2188871337663 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-10151917889 : Int) * 1099511627776 * (2188871337663 : Int) = (-10151917889 : Int) * 1099511627776 * (2188871337663 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G033082E2LogDown - (1 : Rat)) / (q11EdgeS004G033082E2LogDown + (1 : Rat))) = N3.frac (-10151917889) (2188871337663) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G033082E2LogDown = ((q11EdgeS004G033082E2LogDown - (1 : Rat)) / (q11EdgeS004G033082E2LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G033082E2LogDown = N3.frac (-10151917889) (2188871337663) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G033082E2LogY = N3.frac (-10151917889) (2188871337663) := rfl
  have hInt23 : (2188871337663 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2188871337663 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-10151917889 : Int) * 2188871337663 = (-10151917889 : Int) * 2188871337663 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G033082E2LogDown = q11EdgeS004G033082E2LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G033082E2LogH0 : Rat := ((971999826648825312068586765551094109005838438054774327104075587762484315894695724772856159562237575707131630466246807476283148 : Rat) / 971992857124342330341523277988839639195665082339541610503768449080083957824175872817163670126284325075520055429931190153956865)
def q11EdgeS004G033082E2LogH1 : Rat := ((67624949716315462252340351090551613465154191796587677933359260112089544567279257551299912932777622923 : Rat) / 202872230747380446452646048111598529040991870718807688813291483064728219844143302767264345866358131585)
def q11EdgeS004G033082E2LogH2 : Rat := ((8468740092010807882979579543132172208600329362150391562095969881405318607968 : Rat) / 42343049855512819603224258654091026001689286401874128270259036595851960158465)
def q11EdgeS004G033082E2LogH3 : Rat := ((252511341298126883985824909394415998591478193625655 : Rat) / 1767549816415271186675934394834441994355706889355597)
def q11EdgeS004G033082E2LogH4 : Rat := ((5855962512688905063251572 : Rat) / 52702735061268720585317259)
def q11EdgeS004G033082E2LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G033082E2LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G033082E2LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G033082E2LogP1 : Rat := ((103061436824998216321 : Rat) / 4791157732842610962301569)
def q11EdgeS004G033082E2LogP2 : Rat := ((10621659760433098423583850844831510775041 : Rat) / 22955192420977547878908238893953792134489699861761)
def q11EdgeS004G033082E2LogP3 : Rat := ((1094683516376501462189734304386262545891703750060517285644161 : Rat) / 109981947676656674294088983517119548056335808836036696805867627521693403009)
def q11EdgeS004G033082E2LogP4 : Rat := ((112819656066403705795987621253288540648187175944085998592982974138217284508551681 : Rat) / 526940859084105055721158566523632542963615248620279711203354501466826545049722864330556742510021121)
def q11EdgeS004G033082E2LogP5 : Rat := ((11627355856305692295787751699382273774105297739885684058503952906076605152222822362361237896046185601 : Rat) / 2524656771751538520367592929841141919988740473609198988321476491117101189153703565758866675652686558637714429688132961438849)
def q11EdgeS004G033082E2LogP6 : Rat := ((1198332001026422144959752165893744141693644061442340587954047364885333412234066357408688665600591400469236975060713393921 : Rat) / 12096028814750846436681768863664254433949957005713558646528287039556767280989845807115403736529307492213344740176367584724415208998986029110890254081)
theorem q11EdgeS004G033082E2LogH6_exact : hsum (q11EdgeS004G033082E2LogY ^ 2) 6 0 = q11EdgeS004G033082E2LogH6 := by
  have hBridge1 : q11EdgeS004G033082E2LogY = N3.frac (-10151917889) (2188871337663) := rfl
  have hInt2 : (2188871337663 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2188871337663 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4791157732842610962301569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-10151917889 : Int) * (-10151917889 : Int) * (4791157732842610962301569 : Int) = (103061436824998216321 : Int) * 2188871337663 * 2188871337663 := rfl
  have hBridge6 : (q11EdgeS004G033082E2LogY * q11EdgeS004G033082E2LogY) = N3.frac (103061436824998216321) (4791157732842610962301569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G033082E2LogY ^ 2) = (q11EdgeS004G033082E2LogY * q11EdgeS004G033082E2LogY) := pow_two q11EdgeS004G033082E2LogY
  have hBridge8 : (q11EdgeS004G033082E2LogY ^ 2) = N3.frac (103061436824998216321) (4791157732842610962301569) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G033082E2LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G033082E2LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G033082E2LogH5_exact : hsum (q11EdgeS004G033082E2LogY ^ 2) 5 1 = q11EdgeS004G033082E2LogH5 := by
  have hBridge1 : q11EdgeS004G033082E2LogY = N3.frac (-10151917889) (2188871337663) := rfl
  have hInt2 : (2188871337663 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2188871337663 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4791157732842610962301569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-10151917889 : Int) * (-10151917889 : Int) * (4791157732842610962301569 : Int) = (103061436824998216321 : Int) * 2188871337663 * 2188871337663 := rfl
  have hBridge6 : (q11EdgeS004G033082E2LogY * q11EdgeS004G033082E2LogY) = N3.frac (103061436824998216321) (4791157732842610962301569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G033082E2LogY ^ 2) = (q11EdgeS004G033082E2LogY * q11EdgeS004G033082E2LogY) := pow_two q11EdgeS004G033082E2LogY
  have hBridge8 : (q11EdgeS004G033082E2LogY ^ 2) = N3.frac (103061436824998216321) (4791157732842610962301569) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G033082E2LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G033082E2LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (4791157732842610962301569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (103061436824998216321 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4791157732842610962301569 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G033082E2LogY ^ 2) * q11EdgeS004G033082E2LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G033082E2LogY ^ 2) * q11EdgeS004G033082E2LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G033082E2LogY ^ 2) * q11EdgeS004G033082E2LogH6)) = q11EdgeS004G033082E2LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G033082E2LogY ^ 2) 5 0 q11EdgeS004G033082E2LogH6 q11EdgeS004G033082E2LogH5 q11EdgeS004G033082E2LogH6_exact hBridge32
theorem q11EdgeS004G033082E2LogH4_exact : hsum (q11EdgeS004G033082E2LogY ^ 2) 4 2 = q11EdgeS004G033082E2LogH4 := by
  have hBridge1 : q11EdgeS004G033082E2LogY = N3.frac (-10151917889) (2188871337663) := rfl
  have hInt2 : (2188871337663 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2188871337663 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4791157732842610962301569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-10151917889 : Int) * (-10151917889 : Int) * (4791157732842610962301569 : Int) = (103061436824998216321 : Int) * 2188871337663 * 2188871337663 := rfl
  have hBridge6 : (q11EdgeS004G033082E2LogY * q11EdgeS004G033082E2LogY) = N3.frac (103061436824998216321) (4791157732842610962301569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G033082E2LogY ^ 2) = (q11EdgeS004G033082E2LogY * q11EdgeS004G033082E2LogY) := pow_two q11EdgeS004G033082E2LogY
  have hBridge8 : (q11EdgeS004G033082E2LogY ^ 2) = N3.frac (103061436824998216321) (4791157732842610962301569) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G033082E2LogH4 = N3.frac (5855962512688905063251572) (52702735061268720585317259) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G033082E2LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (4791157732842610962301569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (52702735061268720585317259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (103061436824998216321 : Int) * (1 : Int) * (52702735061268720585317259 : Int) = (103061436824998216321 : Int) * 4791157732842610962301569 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G033082E2LogY ^ 2) * q11EdgeS004G033082E2LogH5) = N3.frac (103061436824998216321) (52702735061268720585317259) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (52702735061268720585317259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (52702735061268720585317259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 52702735061268720585317259 + (103061436824998216321 : Int) * 9) * (52702735061268720585317259 : Int) = (5855962512688905063251572 : Int) * 9 * 52702735061268720585317259 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G033082E2LogY ^ 2) * q11EdgeS004G033082E2LogH5)) = N3.frac (5855962512688905063251572) (52702735061268720585317259) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (52702735061268720585317259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (52702735061268720585317259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (5855962512688905063251572 : Int) * 52702735061268720585317259 = (5855962512688905063251572 : Int) * 52702735061268720585317259 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G033082E2LogY ^ 2) * q11EdgeS004G033082E2LogH5)) = q11EdgeS004G033082E2LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G033082E2LogY ^ 2) 4 1 q11EdgeS004G033082E2LogH5 q11EdgeS004G033082E2LogH4 q11EdgeS004G033082E2LogH5_exact hBridge32
theorem q11EdgeS004G033082E2LogH3_exact : hsum (q11EdgeS004G033082E2LogY ^ 2) 3 3 = q11EdgeS004G033082E2LogH3 := by
  have hBridge1 : q11EdgeS004G033082E2LogY = N3.frac (-10151917889) (2188871337663) := rfl
  have hInt2 : (2188871337663 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2188871337663 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4791157732842610962301569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-10151917889 : Int) * (-10151917889 : Int) * (4791157732842610962301569 : Int) = (103061436824998216321 : Int) * 2188871337663 * 2188871337663 := rfl
  have hBridge6 : (q11EdgeS004G033082E2LogY * q11EdgeS004G033082E2LogY) = N3.frac (103061436824998216321) (4791157732842610962301569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G033082E2LogY ^ 2) = (q11EdgeS004G033082E2LogY * q11EdgeS004G033082E2LogY) := pow_two q11EdgeS004G033082E2LogY
  have hBridge8 : (q11EdgeS004G033082E2LogY ^ 2) = N3.frac (103061436824998216321) (4791157732842610962301569) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G033082E2LogH3 = N3.frac (252511341298126883985824909394415998591478193625655) (1767549816415271186675934394834441994355706889355597) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G033082E2LogH4 = N3.frac (5855962512688905063251572) (52702735061268720585317259) := rfl
  have hInt19 : (4791157732842610962301569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (52702735061268720585317259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (252507116630753026667990627833491713479386698479371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (103061436824998216321 : Int) * (5855962512688905063251572 : Int) * (252507116630753026667990627833491713479386698479371 : Int) = (603523910551045404897365846326444584499306612 : Int) * 4791157732842610962301569 * 52702735061268720585317259 := rfl
  have hBridge23 : ((q11EdgeS004G033082E2LogY ^ 2) * q11EdgeS004G033082E2LogH4) = N3.frac (603523910551045404897365846326444584499306612) (252507116630753026667990627833491713479386698479371) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (252507116630753026667990627833491713479386698479371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1767549816415271186675934394834441994355706889355597 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 252507116630753026667990627833491713479386698479371 + (603523910551045404897365846326444584499306612 : Int) * 7) * (1767549816415271186675934394834441994355706889355597 : Int) = (252511341298126883985824909394415998591478193625655 : Int) * 7 * 252507116630753026667990627833491713479386698479371 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G033082E2LogY ^ 2) * q11EdgeS004G033082E2LogH4)) = N3.frac (252511341298126883985824909394415998591478193625655) (1767549816415271186675934394834441994355706889355597) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1767549816415271186675934394834441994355706889355597 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1767549816415271186675934394834441994355706889355597 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (252511341298126883985824909394415998591478193625655 : Int) * 1767549816415271186675934394834441994355706889355597 = (252511341298126883985824909394415998591478193625655 : Int) * 1767549816415271186675934394834441994355706889355597 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G033082E2LogY ^ 2) * q11EdgeS004G033082E2LogH4)) = q11EdgeS004G033082E2LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G033082E2LogY ^ 2) 3 2 q11EdgeS004G033082E2LogH4 q11EdgeS004G033082E2LogH3 q11EdgeS004G033082E2LogH4_exact hBridge32
theorem q11EdgeS004G033082E2LogH2_exact : hsum (q11EdgeS004G033082E2LogY ^ 2) 2 4 = q11EdgeS004G033082E2LogH2 := by
  have hBridge1 : q11EdgeS004G033082E2LogY = N3.frac (-10151917889) (2188871337663) := rfl
  have hInt2 : (2188871337663 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2188871337663 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4791157732842610962301569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-10151917889 : Int) * (-10151917889 : Int) * (4791157732842610962301569 : Int) = (103061436824998216321 : Int) * 2188871337663 * 2188871337663 := rfl
  have hBridge6 : (q11EdgeS004G033082E2LogY * q11EdgeS004G033082E2LogY) = N3.frac (103061436824998216321) (4791157732842610962301569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G033082E2LogY ^ 2) = (q11EdgeS004G033082E2LogY * q11EdgeS004G033082E2LogY) := pow_two q11EdgeS004G033082E2LogY
  have hBridge8 : (q11EdgeS004G033082E2LogY ^ 2) = N3.frac (103061436824998216321) (4791157732842610962301569) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G033082E2LogH2 = N3.frac (8468740092010807882979579543132172208600329362150391562095969881405318607968) (42343049855512819603224258654091026001689286401874128270259036595851960158465) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G033082E2LogH3 = N3.frac (252511341298126883985824909394415998591478193625655) (1767549816415271186675934394834441994355706889355597) := rfl
  have hInt19 : (4791157732842610962301569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1767549816415271186675934394834441994355706889355597 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (8468609971102563920644851730818205200337857280374825654051807319170392031693 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (103061436824998216321 : Int) * (252511341298126883985824909394415998591478193625655 : Int) * (8468609971102563920644851730818205200337857280374825654051807319170392031693 : Int) = (26024181648792466945562462793401652494416355113181608832512446985315255 : Int) * 4791157732842610962301569 * 1767549816415271186675934394834441994355706889355597 := rfl
  have hBridge23 : ((q11EdgeS004G033082E2LogY ^ 2) * q11EdgeS004G033082E2LogH3) = N3.frac (26024181648792466945562462793401652494416355113181608832512446985315255) (8468609971102563920644851730818205200337857280374825654051807319170392031693) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (8468609971102563920644851730818205200337857280374825654051807319170392031693 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (42343049855512819603224258654091026001689286401874128270259036595851960158465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 8468609971102563920644851730818205200337857280374825654051807319170392031693 + (26024181648792466945562462793401652494416355113181608832512446985315255 : Int) * 5) * (42343049855512819603224258654091026001689286401874128270259036595851960158465 : Int) = (8468740092010807882979579543132172208600329362150391562095969881405318607968 : Int) * 5 * 8468609971102563920644851730818205200337857280374825654051807319170392031693 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G033082E2LogY ^ 2) * q11EdgeS004G033082E2LogH3)) = N3.frac (8468740092010807882979579543132172208600329362150391562095969881405318607968) (42343049855512819603224258654091026001689286401874128270259036595851960158465) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (42343049855512819603224258654091026001689286401874128270259036595851960158465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (42343049855512819603224258654091026001689286401874128270259036595851960158465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8468740092010807882979579543132172208600329362150391562095969881405318607968 : Int) * 42343049855512819603224258654091026001689286401874128270259036595851960158465 = (8468740092010807882979579543132172208600329362150391562095969881405318607968 : Int) * 42343049855512819603224258654091026001689286401874128270259036595851960158465 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G033082E2LogY ^ 2) * q11EdgeS004G033082E2LogH3)) = q11EdgeS004G033082E2LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G033082E2LogY ^ 2) 2 3 q11EdgeS004G033082E2LogH3 q11EdgeS004G033082E2LogH2 q11EdgeS004G033082E2LogH3_exact hBridge32
theorem q11EdgeS004G033082E2LogH1_exact : hsum (q11EdgeS004G033082E2LogY ^ 2) 1 5 = q11EdgeS004G033082E2LogH1 := by
  have hBridge1 : q11EdgeS004G033082E2LogY = N3.frac (-10151917889) (2188871337663) := rfl
  have hInt2 : (2188871337663 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2188871337663 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4791157732842610962301569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-10151917889 : Int) * (-10151917889 : Int) * (4791157732842610962301569 : Int) = (103061436824998216321 : Int) * 2188871337663 * 2188871337663 := rfl
  have hBridge6 : (q11EdgeS004G033082E2LogY * q11EdgeS004G033082E2LogY) = N3.frac (103061436824998216321) (4791157732842610962301569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G033082E2LogY ^ 2) = (q11EdgeS004G033082E2LogY * q11EdgeS004G033082E2LogY) := pow_two q11EdgeS004G033082E2LogY
  have hBridge8 : (q11EdgeS004G033082E2LogY ^ 2) = N3.frac (103061436824998216321) (4791157732842610962301569) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G033082E2LogH1 = N3.frac (67624949716315462252340351090551613465154191796587677933359260112089544567279257551299912932777622923) (202872230747380446452646048111598529040991870718807688813291483064728219844143302767264345866358131585) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G033082E2LogH2 = N3.frac (8468740092010807882979579543132172208600329362150391562095969881405318607968) (42343049855512819603224258654091026001689286401874128270259036595851960158465) := rfl
  have hInt19 : (4791157732842610962301569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (42343049855512819603224258654091026001689286401874128270259036595851960158465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (202872230747380446452646048111598529040991870718807688813291483064728219844143302767264345866358131585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (103061436824998216321 : Int) * (8468740092010807882979579543132172208600329362150391562095969881405318607968 : Int) * (202872230747380446452646048111598529040991870718807688813291483064728219844143302767264345866358131585 : Int) = (872800521980101458335053352103784823568223651781662262099090513471285898156628878464310658245728 : Int) * 4791157732842610962301569 * 42343049855512819603224258654091026001689286401874128270259036595851960158465 := rfl
  have hBridge23 : ((q11EdgeS004G033082E2LogY ^ 2) * q11EdgeS004G033082E2LogH2) = N3.frac (872800521980101458335053352103784823568223651781662262099090513471285898156628878464310658245728) (202872230747380446452646048111598529040991870718807688813291483064728219844143302767264345866358131585) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (202872230747380446452646048111598529040991870718807688813291483064728219844143302767264345866358131585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (202872230747380446452646048111598529040991870718807688813291483064728219844143302767264345866358131585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 202872230747380446452646048111598529040991870718807688813291483064728219844143302767264345866358131585 + (872800521980101458335053352103784823568223651781662262099090513471285898156628878464310658245728 : Int) * 3) * (202872230747380446452646048111598529040991870718807688813291483064728219844143302767264345866358131585 : Int) = (67624949716315462252340351090551613465154191796587677933359260112089544567279257551299912932777622923 : Int) * 3 * 202872230747380446452646048111598529040991870718807688813291483064728219844143302767264345866358131585 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G033082E2LogY ^ 2) * q11EdgeS004G033082E2LogH2)) = N3.frac (67624949716315462252340351090551613465154191796587677933359260112089544567279257551299912932777622923) (202872230747380446452646048111598529040991870718807688813291483064728219844143302767264345866358131585) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (202872230747380446452646048111598529040991870718807688813291483064728219844143302767264345866358131585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (202872230747380446452646048111598529040991870718807688813291483064728219844143302767264345866358131585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (67624949716315462252340351090551613465154191796587677933359260112089544567279257551299912932777622923 : Int) * 202872230747380446452646048111598529040991870718807688813291483064728219844143302767264345866358131585 = (67624949716315462252340351090551613465154191796587677933359260112089544567279257551299912932777622923 : Int) * 202872230747380446452646048111598529040991870718807688813291483064728219844143302767264345866358131585 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G033082E2LogY ^ 2) * q11EdgeS004G033082E2LogH2)) = q11EdgeS004G033082E2LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G033082E2LogY ^ 2) 1 4 q11EdgeS004G033082E2LogH2 q11EdgeS004G033082E2LogH1 q11EdgeS004G033082E2LogH2_exact hBridge32
theorem q11EdgeS004G033082E2LogH0_exact : hsum (q11EdgeS004G033082E2LogY ^ 2) 0 6 = q11EdgeS004G033082E2LogH0 := by
  have hBridge1 : q11EdgeS004G033082E2LogY = N3.frac (-10151917889) (2188871337663) := rfl
  have hInt2 : (2188871337663 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2188871337663 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4791157732842610962301569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-10151917889 : Int) * (-10151917889 : Int) * (4791157732842610962301569 : Int) = (103061436824998216321 : Int) * 2188871337663 * 2188871337663 := rfl
  have hBridge6 : (q11EdgeS004G033082E2LogY * q11EdgeS004G033082E2LogY) = N3.frac (103061436824998216321) (4791157732842610962301569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G033082E2LogY ^ 2) = (q11EdgeS004G033082E2LogY * q11EdgeS004G033082E2LogY) := pow_two q11EdgeS004G033082E2LogY
  have hBridge8 : (q11EdgeS004G033082E2LogY ^ 2) = N3.frac (103061436824998216321) (4791157732842610962301569) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G033082E2LogH0 = N3.frac (971999826648825312068586765551094109005838438054774327104075587762484315894695724772856159562237575707131630466246807476283148) (971992857124342330341523277988839639195665082339541610503768449080083957824175872817163670126284325075520055429931190153956865) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G033082E2LogH1 = N3.frac (67624949716315462252340351090551613465154191796587677933359260112089544567279257551299912932777622923) (202872230747380446452646048111598529040991870718807688813291483064728219844143302767264345866358131585) := rfl
  have hInt19 : (4791157732842610962301569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (202872230747380446452646048111598529040991870718807688813291483064728219844143302767264345866358131585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (971992857124342330341523277988839639195665082339541610503768449080083957824175872817163670126284325075520055429931190153956865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (103061436824998216321 : Int) * (67624949716315462252340351090551613465154191796587677933359260112089544567279257551299912932777622923 : Int) * (971992857124342330341523277988839639195665082339541610503768449080083957824175872817163670126284325075520055429931190153956865 : Int) = (6969524482981727063487562254469810173355715232716600307138682400358070519851955692489435953250631611575036315617322326283 : Int) * 4791157732842610962301569 * 202872230747380446452646048111598529040991870718807688813291483064728219844143302767264345866358131585 := rfl
  have hBridge23 : ((q11EdgeS004G033082E2LogY ^ 2) * q11EdgeS004G033082E2LogH1) = N3.frac (6969524482981727063487562254469810173355715232716600307138682400358070519851955692489435953250631611575036315617322326283) (971992857124342330341523277988839639195665082339541610503768449080083957824175872817163670126284325075520055429931190153956865) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (971992857124342330341523277988839639195665082339541610503768449080083957824175872817163670126284325075520055429931190153956865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (971992857124342330341523277988839639195665082339541610503768449080083957824175872817163670126284325075520055429931190153956865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 971992857124342330341523277988839639195665082339541610503768449080083957824175872817163670126284325075520055429931190153956865 + (6969524482981727063487562254469810173355715232716600307138682400358070519851955692489435953250631611575036315617322326283 : Int) * 1) * (971992857124342330341523277988839639195665082339541610503768449080083957824175872817163670126284325075520055429931190153956865 : Int) = (971999826648825312068586765551094109005838438054774327104075587762484315894695724772856159562237575707131630466246807476283148 : Int) * 1 * 971992857124342330341523277988839639195665082339541610503768449080083957824175872817163670126284325075520055429931190153956865 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G033082E2LogY ^ 2) * q11EdgeS004G033082E2LogH1)) = N3.frac (971999826648825312068586765551094109005838438054774327104075587762484315894695724772856159562237575707131630466246807476283148) (971992857124342330341523277988839639195665082339541610503768449080083957824175872817163670126284325075520055429931190153956865) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (971992857124342330341523277988839639195665082339541610503768449080083957824175872817163670126284325075520055429931190153956865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (971992857124342330341523277988839639195665082339541610503768449080083957824175872817163670126284325075520055429931190153956865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (971999826648825312068586765551094109005838438054774327104075587762484315894695724772856159562237575707131630466246807476283148 : Int) * 971992857124342330341523277988839639195665082339541610503768449080083957824175872817163670126284325075520055429931190153956865 = (971999826648825312068586765551094109005838438054774327104075587762484315894695724772856159562237575707131630466246807476283148 : Int) * 971992857124342330341523277988839639195665082339541610503768449080083957824175872817163670126284325075520055429931190153956865 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G033082E2LogY ^ 2) * q11EdgeS004G033082E2LogH1)) = q11EdgeS004G033082E2LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G033082E2LogY ^ 2) 0 5 q11EdgeS004G033082E2LogH1 q11EdgeS004G033082E2LogH0 q11EdgeS004G033082E2LogH1_exact hBridge32
theorem q11EdgeS004G033082E2LogP0_exact : (q11EdgeS004G033082E2LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G033082E2LogP0 := by
  have hBridge1 : q11EdgeS004G033082E2LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G033082E2LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G033082E2LogP1_exact : (q11EdgeS004G033082E2LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G033082E2LogP1 := by
  have hBridge1 : q11EdgeS004G033082E2LogP1 = N3.frac (103061436824998216321) (4791157732842610962301569) := rfl
  have hBridge2 : q11EdgeS004G033082E2LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G033082E2LogY = N3.frac (-10151917889) (2188871337663) := rfl
  have hInt4 : (2188871337663 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2188871337663 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4791157732842610962301569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-10151917889 : Int) * (-10151917889 : Int) * (4791157732842610962301569 : Int) = (103061436824998216321 : Int) * 2188871337663 * 2188871337663 := rfl
  have hBridge8 : (q11EdgeS004G033082E2LogY * q11EdgeS004G033082E2LogY) = N3.frac (103061436824998216321) (4791157732842610962301569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G033082E2LogY ^ 2) = (q11EdgeS004G033082E2LogY * q11EdgeS004G033082E2LogY) := pow_two q11EdgeS004G033082E2LogY
  have hBridge10 : (q11EdgeS004G033082E2LogY ^ 2) = N3.frac (103061436824998216321) (4791157732842610962301569) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4791157732842610962301569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4791157732842610962301569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (103061436824998216321 : Int) * (4791157732842610962301569 : Int) = (103061436824998216321 : Int) * 1 * 4791157732842610962301569 := rfl
  have hBridge15 : (q11EdgeS004G033082E2LogP0 * (q11EdgeS004G033082E2LogY ^ 2)) = N3.frac (103061436824998216321) (4791157732842610962301569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4791157732842610962301569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4791157732842610962301569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (103061436824998216321 : Int) * 4791157732842610962301569 = (103061436824998216321 : Int) * 4791157732842610962301569 := rfl
  have hBridge19 : (q11EdgeS004G033082E2LogP0 * (q11EdgeS004G033082E2LogY ^ 2)) = q11EdgeS004G033082E2LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G033082E2LogY ^ 2) 0 q11EdgeS004G033082E2LogP0 q11EdgeS004G033082E2LogP1 q11EdgeS004G033082E2LogP0_exact hBridge19
theorem q11EdgeS004G033082E2LogP2_exact : (q11EdgeS004G033082E2LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G033082E2LogP2 := by
  have hBridge1 : q11EdgeS004G033082E2LogP2 = N3.frac (10621659760433098423583850844831510775041) (22955192420977547878908238893953792134489699861761) := rfl
  have hBridge2 : q11EdgeS004G033082E2LogP1 = N3.frac (103061436824998216321) (4791157732842610962301569) := rfl
  have hBridge3 : q11EdgeS004G033082E2LogY = N3.frac (-10151917889) (2188871337663) := rfl
  have hInt4 : (2188871337663 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2188871337663 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4791157732842610962301569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-10151917889 : Int) * (-10151917889 : Int) * (4791157732842610962301569 : Int) = (103061436824998216321 : Int) * 2188871337663 * 2188871337663 := rfl
  have hBridge8 : (q11EdgeS004G033082E2LogY * q11EdgeS004G033082E2LogY) = N3.frac (103061436824998216321) (4791157732842610962301569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G033082E2LogY ^ 2) = (q11EdgeS004G033082E2LogY * q11EdgeS004G033082E2LogY) := pow_two q11EdgeS004G033082E2LogY
  have hBridge10 : (q11EdgeS004G033082E2LogY ^ 2) = N3.frac (103061436824998216321) (4791157732842610962301569) := hBridge9.trans hBridge8
  have hInt11 : (4791157732842610962301569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4791157732842610962301569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (22955192420977547878908238893953792134489699861761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (103061436824998216321 : Int) * (103061436824998216321 : Int) * (22955192420977547878908238893953792134489699861761 : Int) = (10621659760433098423583850844831510775041 : Int) * 4791157732842610962301569 * 4791157732842610962301569 := rfl
  have hBridge15 : (q11EdgeS004G033082E2LogP1 * (q11EdgeS004G033082E2LogY ^ 2)) = N3.frac (10621659760433098423583850844831510775041) (22955192420977547878908238893953792134489699861761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (22955192420977547878908238893953792134489699861761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (22955192420977547878908238893953792134489699861761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (10621659760433098423583850844831510775041 : Int) * 22955192420977547878908238893953792134489699861761 = (10621659760433098423583850844831510775041 : Int) * 22955192420977547878908238893953792134489699861761 := rfl
  have hBridge19 : (q11EdgeS004G033082E2LogP1 * (q11EdgeS004G033082E2LogY ^ 2)) = q11EdgeS004G033082E2LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G033082E2LogY ^ 2) 1 q11EdgeS004G033082E2LogP1 q11EdgeS004G033082E2LogP2 q11EdgeS004G033082E2LogP1_exact hBridge19
theorem q11EdgeS004G033082E2LogP3_exact : (q11EdgeS004G033082E2LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G033082E2LogP3 := by
  have hBridge1 : q11EdgeS004G033082E2LogP3 = N3.frac (1094683516376501462189734304386262545891703750060517285644161) (109981947676656674294088983517119548056335808836036696805867627521693403009) := rfl
  have hBridge2 : q11EdgeS004G033082E2LogP2 = N3.frac (10621659760433098423583850844831510775041) (22955192420977547878908238893953792134489699861761) := rfl
  have hBridge3 : q11EdgeS004G033082E2LogY = N3.frac (-10151917889) (2188871337663) := rfl
  have hInt4 : (2188871337663 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2188871337663 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4791157732842610962301569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-10151917889 : Int) * (-10151917889 : Int) * (4791157732842610962301569 : Int) = (103061436824998216321 : Int) * 2188871337663 * 2188871337663 := rfl
  have hBridge8 : (q11EdgeS004G033082E2LogY * q11EdgeS004G033082E2LogY) = N3.frac (103061436824998216321) (4791157732842610962301569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G033082E2LogY ^ 2) = (q11EdgeS004G033082E2LogY * q11EdgeS004G033082E2LogY) := pow_two q11EdgeS004G033082E2LogY
  have hBridge10 : (q11EdgeS004G033082E2LogY ^ 2) = N3.frac (103061436824998216321) (4791157732842610962301569) := hBridge9.trans hBridge8
  have hInt11 : (22955192420977547878908238893953792134489699861761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4791157732842610962301569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (109981947676656674294088983517119548056335808836036696805867627521693403009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (10621659760433098423583850844831510775041 : Int) * (103061436824998216321 : Int) * (109981947676656674294088983517119548056335808836036696805867627521693403009 : Int) = (1094683516376501462189734304386262545891703750060517285644161 : Int) * 22955192420977547878908238893953792134489699861761 * 4791157732842610962301569 := rfl
  have hBridge15 : (q11EdgeS004G033082E2LogP2 * (q11EdgeS004G033082E2LogY ^ 2)) = N3.frac (1094683516376501462189734304386262545891703750060517285644161) (109981947676656674294088983517119548056335808836036696805867627521693403009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (109981947676656674294088983517119548056335808836036696805867627521693403009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (109981947676656674294088983517119548056335808836036696805867627521693403009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1094683516376501462189734304386262545891703750060517285644161 : Int) * 109981947676656674294088983517119548056335808836036696805867627521693403009 = (1094683516376501462189734304386262545891703750060517285644161 : Int) * 109981947676656674294088983517119548056335808836036696805867627521693403009 := rfl
  have hBridge19 : (q11EdgeS004G033082E2LogP2 * (q11EdgeS004G033082E2LogY ^ 2)) = q11EdgeS004G033082E2LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G033082E2LogY ^ 2) 2 q11EdgeS004G033082E2LogP2 q11EdgeS004G033082E2LogP3 q11EdgeS004G033082E2LogP2_exact hBridge19
theorem q11EdgeS004G033082E2LogP4_exact : (q11EdgeS004G033082E2LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G033082E2LogP4 := by
  have hBridge1 : q11EdgeS004G033082E2LogP4 = N3.frac (112819656066403705795987621253288540648187175944085998592982974138217284508551681) (526940859084105055721158566523632542963615248620279711203354501466826545049722864330556742510021121) := rfl
  have hBridge2 : q11EdgeS004G033082E2LogP3 = N3.frac (1094683516376501462189734304386262545891703750060517285644161) (109981947676656674294088983517119548056335808836036696805867627521693403009) := rfl
  have hBridge3 : q11EdgeS004G033082E2LogY = N3.frac (-10151917889) (2188871337663) := rfl
  have hInt4 : (2188871337663 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2188871337663 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4791157732842610962301569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-10151917889 : Int) * (-10151917889 : Int) * (4791157732842610962301569 : Int) = (103061436824998216321 : Int) * 2188871337663 * 2188871337663 := rfl
  have hBridge8 : (q11EdgeS004G033082E2LogY * q11EdgeS004G033082E2LogY) = N3.frac (103061436824998216321) (4791157732842610962301569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G033082E2LogY ^ 2) = (q11EdgeS004G033082E2LogY * q11EdgeS004G033082E2LogY) := pow_two q11EdgeS004G033082E2LogY
  have hBridge10 : (q11EdgeS004G033082E2LogY ^ 2) = N3.frac (103061436824998216321) (4791157732842610962301569) := hBridge9.trans hBridge8
  have hInt11 : (109981947676656674294088983517119548056335808836036696805867627521693403009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4791157732842610962301569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (526940859084105055721158566523632542963615248620279711203354501466826545049722864330556742510021121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1094683516376501462189734304386262545891703750060517285644161 : Int) * (103061436824998216321 : Int) * (526940859084105055721158566523632542963615248620279711203354501466826545049722864330556742510021121 : Int) = (112819656066403705795987621253288540648187175944085998592982974138217284508551681 : Int) * 109981947676656674294088983517119548056335808836036696805867627521693403009 * 4791157732842610962301569 := rfl
  have hBridge15 : (q11EdgeS004G033082E2LogP3 * (q11EdgeS004G033082E2LogY ^ 2)) = N3.frac (112819656066403705795987621253288540648187175944085998592982974138217284508551681) (526940859084105055721158566523632542963615248620279711203354501466826545049722864330556742510021121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (526940859084105055721158566523632542963615248620279711203354501466826545049722864330556742510021121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (526940859084105055721158566523632542963615248620279711203354501466826545049722864330556742510021121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (112819656066403705795987621253288540648187175944085998592982974138217284508551681 : Int) * 526940859084105055721158566523632542963615248620279711203354501466826545049722864330556742510021121 = (112819656066403705795987621253288540648187175944085998592982974138217284508551681 : Int) * 526940859084105055721158566523632542963615248620279711203354501466826545049722864330556742510021121 := rfl
  have hBridge19 : (q11EdgeS004G033082E2LogP3 * (q11EdgeS004G033082E2LogY ^ 2)) = q11EdgeS004G033082E2LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G033082E2LogY ^ 2) 3 q11EdgeS004G033082E2LogP3 q11EdgeS004G033082E2LogP4 q11EdgeS004G033082E2LogP3_exact hBridge19
theorem q11EdgeS004G033082E2LogP5_exact : (q11EdgeS004G033082E2LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G033082E2LogP5 := by
  have hBridge1 : q11EdgeS004G033082E2LogP5 = N3.frac (11627355856305692295787751699382273774105297739885684058503952906076605152222822362361237896046185601) (2524656771751538520367592929841141919988740473609198988321476491117101189153703565758866675652686558637714429688132961438849) := rfl
  have hBridge2 : q11EdgeS004G033082E2LogP4 = N3.frac (112819656066403705795987621253288540648187175944085998592982974138217284508551681) (526940859084105055721158566523632542963615248620279711203354501466826545049722864330556742510021121) := rfl
  have hBridge3 : q11EdgeS004G033082E2LogY = N3.frac (-10151917889) (2188871337663) := rfl
  have hInt4 : (2188871337663 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2188871337663 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4791157732842610962301569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-10151917889 : Int) * (-10151917889 : Int) * (4791157732842610962301569 : Int) = (103061436824998216321 : Int) * 2188871337663 * 2188871337663 := rfl
  have hBridge8 : (q11EdgeS004G033082E2LogY * q11EdgeS004G033082E2LogY) = N3.frac (103061436824998216321) (4791157732842610962301569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G033082E2LogY ^ 2) = (q11EdgeS004G033082E2LogY * q11EdgeS004G033082E2LogY) := pow_two q11EdgeS004G033082E2LogY
  have hBridge10 : (q11EdgeS004G033082E2LogY ^ 2) = N3.frac (103061436824998216321) (4791157732842610962301569) := hBridge9.trans hBridge8
  have hInt11 : (526940859084105055721158566523632542963615248620279711203354501466826545049722864330556742510021121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4791157732842610962301569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2524656771751538520367592929841141919988740473609198988321476491117101189153703565758866675652686558637714429688132961438849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (112819656066403705795987621253288540648187175944085998592982974138217284508551681 : Int) * (103061436824998216321 : Int) * (2524656771751538520367592929841141919988740473609198988321476491117101189153703565758866675652686558637714429688132961438849 : Int) = (11627355856305692295787751699382273774105297739885684058503952906076605152222822362361237896046185601 : Int) * 526940859084105055721158566523632542963615248620279711203354501466826545049722864330556742510021121 * 4791157732842610962301569 := rfl
  have hBridge15 : (q11EdgeS004G033082E2LogP4 * (q11EdgeS004G033082E2LogY ^ 2)) = N3.frac (11627355856305692295787751699382273774105297739885684058503952906076605152222822362361237896046185601) (2524656771751538520367592929841141919988740473609198988321476491117101189153703565758866675652686558637714429688132961438849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2524656771751538520367592929841141919988740473609198988321476491117101189153703565758866675652686558637714429688132961438849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2524656771751538520367592929841141919988740473609198988321476491117101189153703565758866675652686558637714429688132961438849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (11627355856305692295787751699382273774105297739885684058503952906076605152222822362361237896046185601 : Int) * 2524656771751538520367592929841141919988740473609198988321476491117101189153703565758866675652686558637714429688132961438849 = (11627355856305692295787751699382273774105297739885684058503952906076605152222822362361237896046185601 : Int) * 2524656771751538520367592929841141919988740473609198988321476491117101189153703565758866675652686558637714429688132961438849 := rfl
  have hBridge19 : (q11EdgeS004G033082E2LogP4 * (q11EdgeS004G033082E2LogY ^ 2)) = q11EdgeS004G033082E2LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G033082E2LogY ^ 2) 4 q11EdgeS004G033082E2LogP4 q11EdgeS004G033082E2LogP5 q11EdgeS004G033082E2LogP4_exact hBridge19
theorem q11EdgeS004G033082E2LogP6_exact : (q11EdgeS004G033082E2LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G033082E2LogP6 := by
  have hBridge1 : q11EdgeS004G033082E2LogP6 = N3.frac (1198332001026422144959752165893744141693644061442340587954047364885333412234066357408688665600591400469236975060713393921) (12096028814750846436681768863664254433949957005713558646528287039556767280989845807115403736529307492213344740176367584724415208998986029110890254081) := rfl
  have hBridge2 : q11EdgeS004G033082E2LogP5 = N3.frac (11627355856305692295787751699382273774105297739885684058503952906076605152222822362361237896046185601) (2524656771751538520367592929841141919988740473609198988321476491117101189153703565758866675652686558637714429688132961438849) := rfl
  have hBridge3 : q11EdgeS004G033082E2LogY = N3.frac (-10151917889) (2188871337663) := rfl
  have hInt4 : (2188871337663 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2188871337663 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4791157732842610962301569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-10151917889 : Int) * (-10151917889 : Int) * (4791157732842610962301569 : Int) = (103061436824998216321 : Int) * 2188871337663 * 2188871337663 := rfl
  have hBridge8 : (q11EdgeS004G033082E2LogY * q11EdgeS004G033082E2LogY) = N3.frac (103061436824998216321) (4791157732842610962301569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G033082E2LogY ^ 2) = (q11EdgeS004G033082E2LogY * q11EdgeS004G033082E2LogY) := pow_two q11EdgeS004G033082E2LogY
  have hBridge10 : (q11EdgeS004G033082E2LogY ^ 2) = N3.frac (103061436824998216321) (4791157732842610962301569) := hBridge9.trans hBridge8
  have hInt11 : (2524656771751538520367592929841141919988740473609198988321476491117101189153703565758866675652686558637714429688132961438849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4791157732842610962301569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (12096028814750846436681768863664254433949957005713558646528287039556767280989845807115403736529307492213344740176367584724415208998986029110890254081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11627355856305692295787751699382273774105297739885684058503952906076605152222822362361237896046185601 : Int) * (103061436824998216321 : Int) * (12096028814750846436681768863664254433949957005713558646528287039556767280989845807115403736529307492213344740176367584724415208998986029110890254081 : Int) = (1198332001026422144959752165893744141693644061442340587954047364885333412234066357408688665600591400469236975060713393921 : Int) * 2524656771751538520367592929841141919988740473609198988321476491117101189153703565758866675652686558637714429688132961438849 * 4791157732842610962301569 := rfl
  have hBridge15 : (q11EdgeS004G033082E2LogP5 * (q11EdgeS004G033082E2LogY ^ 2)) = N3.frac (1198332001026422144959752165893744141693644061442340587954047364885333412234066357408688665600591400469236975060713393921) (12096028814750846436681768863664254433949957005713558646528287039556767280989845807115403736529307492213344740176367584724415208998986029110890254081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (12096028814750846436681768863664254433949957005713558646528287039556767280989845807115403736529307492213344740176367584724415208998986029110890254081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (12096028814750846436681768863664254433949957005713558646528287039556767280989845807115403736529307492213344740176367584724415208998986029110890254081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1198332001026422144959752165893744141693644061442340587954047364885333412234066357408688665600591400469236975060713393921 : Int) * 12096028814750846436681768863664254433949957005713558646528287039556767280989845807115403736529307492213344740176367584724415208998986029110890254081 = (1198332001026422144959752165893744141693644061442340587954047364885333412234066357408688665600591400469236975060713393921 : Int) * 12096028814750846436681768863664254433949957005713558646528287039556767280989845807115403736529307492213344740176367584724415208998986029110890254081 := rfl
  have hBridge19 : (q11EdgeS004G033082E2LogP5 * (q11EdgeS004G033082E2LogY ^ 2)) = q11EdgeS004G033082E2LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G033082E2LogY ^ 2) 5 q11EdgeS004G033082E2LogP5 q11EdgeS004G033082E2LogP6 q11EdgeS004G033082E2LogP5_exact hBridge19
def q11EdgeS004G033082E2LogPositive : QI := ⟨((-10199075303 : Rat) / 1099511627776), ((-10199075301 : Rat) / 1099511627776)⟩
theorem q11EdgeS004G033082E2LogPositive_exact : logPos q11EdgeS004G033082E2LogArgument q11EdgeS004G033082E2LogK = q11EdgeS004G033082E2LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G033082E2LogArgument q11EdgeS004G033082E2LogK q11EdgeS004G033082E2LogDown q11EdgeS004G033082E2LogUp q11EdgeS004G033082E2LogY q11EdgeS004G033082E2LogH0 q11EdgeS004G033082E2LogP6 q11EdgeS004G033082E2LogPositive
    q11EdgeS004G033082E2LogDown_exact q11EdgeS004G033082E2LogUp_exact q11EdgeS004G033082E2LogY_exact q11EdgeS004G033082E2LogH0_exact q11EdgeS004G033082E2LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G033082E2LogDown = N3.frac (1089359709887) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G033082E2LogUp = N3.frac (17021245467) (17179869184) := rfl
  have hBridge6 : q11EdgeS004G033082E2LogY = N3.frac (-10151917889) (2188871337663) := rfl
  have hBridge7 : q11EdgeS004G033082E2LogH0 = N3.frac (971999826648825312068586765551094109005838438054774327104075587762484315894695724772856159562237575707131630466246807476283148) (971992857124342330341523277988839639195665082339541610503768449080083957824175872817163670126284325075520055429931190153956865) := rfl
  have hBridge8 : q11EdgeS004G033082E2LogP6 = N3.frac (1198332001026422144959752165893744141693644061442340587954047364885333412234066357408688665600591400469236975060713393921) (12096028814750846436681768863664254433949957005713558646528287039556767280989845807115403736529307492213344740176367584724415208998986029110890254081) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1089359709887 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1089359709886 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G033082E2LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (2188871337663 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2188871337662 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-10151917889 : Int) * 1 < (0 : Int) * 2188871337663 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10151917888 rfl
  have hBridge16 : q11EdgeS004G033082E2LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS004G033082E2LogY) = N3.frac (10151917889) (2188871337663) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-10151917889) (2188871337663))
  have hInt18 : (2188871337663 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (971992857124342330341523277988839639195665082339541610503768449080083957824175872817163670126284325075520055429931190153956865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2127567305372640436133784689124484025431413714171493482541632976440338274574951117693875602854926442763922717224297390760337178004951906495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-10151917889 : Int) * (971999826648825312068586765551094109005838438054774327104075587762484315894695724772856159562237575707131630466246807476283148 : Int) * (2127567305372640436133784689124484025431413714171493482541632976440338274574951117693875602854926442763922717224297390760337178004951906495 : Int) = (-9867662428261108606425093580146801228738887244732081853185802524214154009613288568533378907883718053689221424208028375507617833410434572 : Int) * 2188871337663 * 971992857124342330341523277988839639195665082339541610503768449080083957824175872817163670126284325075520055429931190153956865 := rfl
  have hBridge22 : (q11EdgeS004G033082E2LogY * q11EdgeS004G033082E2LogH0) = N3.frac (-9867662428261108606425093580146801228738887244732081853185802524214154009613288568533378907883718053689221424208028375507617833410434572) (2127567305372640436133784689124484025431413714171493482541632976440338274574951117693875602854926442763922717224297390760337178004951906495) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2127567305372640436133784689124484025431413714171493482541632976440338274574951117693875602854926442763922717224297390760337178004951906495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2127567305372640436133784689124484025431413714171493482541632976440338274574951117693875602854926442763922717224297390760337178004951906495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-9867662428261108606425093580146801228738887244732081853185802524214154009613288568533378907883718053689221424208028375507617833410434572 : Int) * (2127567305372640436133784689124484025431413714171493482541632976440338274574951117693875602854926442763922717224297390760337178004951906495 : Int) = (-19735324856522217212850187160293602457477774489464163706371605048428308019226577137066757815767436107378442848416056751015235666820869144 : Int) * 1 * 2127567305372640436133784689124484025431413714171493482541632976440338274574951117693875602854926442763922717224297390760337178004951906495 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS004G033082E2LogY * q11EdgeS004G033082E2LogH0)) = N3.frac (-19735324856522217212850187160293602457477774489464163706371605048428308019226577137066757815767436107378442848416056751015235666820869144) (2127567305372640436133784689124484025431413714171493482541632976440338274574951117693875602854926442763922717224297390760337178004951906495) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2188871337663 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (12096028814750846436681768863664254433949957005713558646528287039556767280989845807115403736529307492213344740176367584724415208998986029110890254081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (26476650772153877665921120443653760078557621271897575248442371443242647392964235182540805660189213707484071858009210893716123203737032264750603009011068414752703 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (10151917889 : Int) * (1198332001026422144959752165893744141693644061442340587954047364885333412234066357408688665600591400469236975060713393921 : Int) * (26476650772153877665921120443653760078557621271897575248442371443242647392964235182540805660189213707484071858009210893716123203737032264750603009011068414752703 : Int) = (12165368078181301335082659197943196825248655904955112556881471353532726701388429708990334148342182767403209841299103164848503752769 : Int) * 2188871337663 * 12096028814750846436681768863664254433949957005713558646528287039556767280989845807115403736529307492213344740176367584724415208998986029110890254081 := rfl
  have hBridge32 : ((-q11EdgeS004G033082E2LogY) * q11EdgeS004G033082E2LogP6) = N3.frac (12165368078181301335082659197943196825248655904955112556881471353532726701388429708990334148342182767403209841299103164848503752769) (26476650772153877665921120443653760078557621271897575248442371443242647392964235182540805660189213707484071858009210893716123203737032264750603009011068414752703) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (2188871337663 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (2188871337663 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (4791157732842610962301569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-10151917889 : Int) * (-10151917889 : Int) * (4791157732842610962301569 : Int) = (103061436824998216321 : Int) * 2188871337663 * 2188871337663 := rfl
  have hBridge37 : (q11EdgeS004G033082E2LogY * q11EdgeS004G033082E2LogY) = N3.frac (103061436824998216321) (4791157732842610962301569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS004G033082E2LogY ^ 2) = (q11EdgeS004G033082E2LogY * q11EdgeS004G033082E2LogY) := pow_two q11EdgeS004G033082E2LogY
  have hBridge39 : (q11EdgeS004G033082E2LogY ^ 2) = N3.frac (103061436824998216321) (4791157732842610962301569) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (4791157732842610962301569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (4791157732842610962301569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 4791157732842610962301569 - (103061436824998216321 : Int) * 1) * (4791157732842610962301569 : Int) = (4791054671405785964085248 : Int) * 1 * 4791157732842610962301569 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS004G033082E2LogY ^ 2)) = N3.frac (4791054671405785964085248) (4791157732842610962301569) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (26476650772153877665921120443653760078557621271897575248442371443242647392964235182540805660189213707484071858009210893716123203737032264750603009011068414752703 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (4791157732842610962301569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (26476081239313790408595159615554486221954310152871593477052012270599170979483483572036344524489060961681145638334306863165001254404904705071535631289032665726976 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (4791054671405785964085248 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (12165368078181301335082659197943196825248655904955112556881471353532726701388429708990334148342182767403209841299103164848503752769 : Int) * 4791157732842610962301569 * (26476081239313790408595159615554486221954310152871593477052012270599170979483483572036344524489060961681145638334306863165001254404904705071535631289032665726976 : Int) = (12165368078181301335082659197943196825248655904955112556881471353532726701388429708990334148342182767403209841299103164848503752769 : Int) * 26476650772153877665921120443653760078557621271897575248442371443242647392964235182540805660189213707484071858009210893716123203737032264750603009011068414752703 * (4791054671405785964085248 : Int) := rfl
  have hBridge50 : (((-q11EdgeS004G033082E2LogY) * q11EdgeS004G033082E2LogP6) / ((1 : Rat) - (q11EdgeS004G033082E2LogY ^ 2))) = N3.frac (12165368078181301335082659197943196825248655904955112556881471353532726701388429708990334148342182767403209841299103164848503752769) (26476081239313790408595159615554486221954310152871593477052012270599170979483483572036344524489060961681145638334306863165001254404904705071535631289032665726976) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (26476081239313790408595159615554486221954310152871593477052012270599170979483483572036344524489060961681145638334306863165001254404904705071535631289032665726976 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (13238040619656895204297579807777243110977155076435796738526006135299585489741741786018172262244530480840572819167153431582500627202452352535767815644516332863488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (12165368078181301335082659197943196825248655904955112556881471353532726701388429708990334148342182767403209841299103164848503752769 : Int) * (13238040619656895204297579807777243110977155076435796738526006135299585489741741786018172262244530480840572819167153431582500627202452352535767815644516332863488 : Int) = (12165368078181301335082659197943196825248655904955112556881471353532726701388429708990334148342182767403209841299103164848503752769 : Int) * 1 * 26476081239313790408595159615554486221954310152871593477052012270599170979483483572036344524489060961681145638334306863165001254404904705071535631289032665726976 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS004G033082E2LogY) * q11EdgeS004G033082E2LogP6) / ((1 : Rat) - (q11EdgeS004G033082E2LogY ^ 2)))) = N3.frac (12165368078181301335082659197943196825248655904955112556881471353532726701388429708990334148342182767403209841299103164848503752769) (13238040619656895204297579807777243110977155076435796738526006135299585489741741786018172262244530480840572819167153431582500627202452352535767815644516332863488) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge61 : (q11EdgeS004G033082E2LogK : Rat) = (0 : Rat) := by simp only [q11EdgeS004G033082E2LogK, Int.cast_ofNat, Int.cast_zero]
  have hBridge62 : (q11EdgeS004G033082E2LogK : Rat) = N3.frac (0) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (0 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS004G033082E2LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((17021245467 : Int) * 1099511627776 - (1089359709887 : Int) * 17179869184) * (1099511627776 : Int) = (1 : Int) * 17179869184 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS004G033082E2LogUp - q11EdgeS004G033082E2LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1089359709887 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1089359709887 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (1089359709887 : Int) = (1 : Int) * 1099511627776 * (1089359709887 : Int) := rfl
  have hBridge77 : ((q11EdgeS004G033082E2LogUp - q11EdgeS004G033082E2LogDown) / q11EdgeS004G033082E2LogDown) = N3.frac (1) (1089359709887) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (2127567305372640436133784689124484025431413714171493482541632976440338274574951117693875602854926442763922717224297390760337178004951906495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (13238040619656895204297579807777243110977155076435796738526006135299585489741741786018172262244530480840572819167153431582500627202452352535767815644516332863488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (5096645638567904653654568225994238597726204704427781744332512362090340413550570587616996320964144235123620535379354071159262741472944155726270609023138788152442880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-19735324856522217212850187160293602457477774489464163706371605048428308019226577137066757815767436107378442848416056751015235666820869144 : Int) * 13238040619656895204297579807777243110977155076435796738526006135299585489741741786018172262244530480840572819167153431582500627202452352535767815644516332863488 - (12165368078181301335082659197943196825248655904955112556881471353532726701388429708990334148342182767403209841299103164848503752769 : Int) * 2127567305372640436133784689124484025431413714171493482541632976440338274574951117693875602854926442763922717224297390760337178004951906495) * (5096645638567904653654568225994238597726204704427781744332512362090340413550570587616996320964144235123620535379354071159262741472944155726270609023138788152442880 : Int) = (-47276510172775745708170958499709417781448393562863333073506750608601373557701100555161716877143276736212513740226181139960661261159796900049958535987194079209921 : Int) * 2127567305372640436133784689124484025431413714171493482541632976440338274574951117693875602854926442763922717224297390760337178004951906495 * 13238040619656895204297579807777243110977155076435796738526006135299585489741741786018172262244530480840572819167153431582500627202452352535767815644516332863488 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS004G033082E2LogY * q11EdgeS004G033082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS004G033082E2LogY) * q11EdgeS004G033082E2LogP6) / ((1 : Rat) - (q11EdgeS004G033082E2LogY ^ 2))))) = N3.frac (-47276510172775745708170958499709417781448393562863333073506750608601373557701100555161716877143276736212513740226181139960661261159796900049958535987194079209921) (5096645638567904653654568225994238597726204704427781744332512362090340413550570587616996320964144235123620535379354071159262741472944155726270609023138788152442880) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (0 : Int) * (693147180559945309417 : Int) * (1 : Int) = (0 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS004G033082E2LogK : Rat) * L2.lo) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (5096645638567904653654568225994238597726204704427781744332512362090340413550570587616996320964144235123620535379354071159262741472944155726270609023138788152442880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (5096645638567904653654568225994238597726204704427781744332512362090340413550570587616996320964144235123620535379354071159262741472944155726270609023138788152442880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-47276510172775745708170958499709417781448393562863333073506750608601373557701100555161716877143276736212513740226181139960661261159796900049958535987194079209921 : Int) * 1 + (0 : Int) * 5096645638567904653654568225994238597726204704427781744332512362090340413550570587616996320964144235123620535379354071159262741472944155726270609023138788152442880) * (5096645638567904653654568225994238597726204704427781744332512362090340413550570587616996320964144235123620535379354071159262741472944155726270609023138788152442880 : Int) = (-47276510172775745708170958499709417781448393562863333073506750608601373557701100555161716877143276736212513740226181139960661261159796900049958535987194079209921 : Int) * 5096645638567904653654568225994238597726204704427781744332512362090340413550570587616996320964144235123620535379354071159262741472944155726270609023138788152442880 * 1 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS004G033082E2LogY * q11EdgeS004G033082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS004G033082E2LogY) * q11EdgeS004G033082E2LogP6) / ((1 : Rat) - (q11EdgeS004G033082E2LogY ^ 2))))) + ((q11EdgeS004G033082E2LogK : Rat) * L2.lo)) = N3.frac (-47276510172775745708170958499709417781448393562863333073506750608601373557701100555161716877143276736212513740226181139960661261159796900049958535987194079209921) (5096645638567904653654568225994238597726204704427781744332512362090340413550570587616996320964144235123620535379354071159262741472944155726270609023138788152442880) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (2127567305372640436133784689124484025431413714171493482541632976440338274574951117693875602854926442763922717224297390760337178004951906495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (13238040619656895204297579807777243110977155076435796738526006135299585489741741786018172262244530480840572819167153431582500627202452352535767815644516332863488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (1698881879522634884551522741998079532575401568142593914777504120696780137850190195872332106988048078374540178459784690386420913824314718575423536341046262717480960 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-19735324856522217212850187160293602457477774489464163706371605048428308019226577137066757815767436107378442848416056751015235666820869144 : Int) * 13238040619656895204297579807777243110977155076435796738526006135299585489741741786018172262244530480840572819167153431582500627202452352535767815644516332863488 + (12165368078181301335082659197943196825248655904955112556881471353532726701388429708990334148342182767403209841299103164848503752769 : Int) * 2127567305372640436133784689124484025431413714171493482541632976440338274574951117693875602854926442763922717224297390760337178004951906495) * (1698881879522634884551522741998079532575401568142593914777504120696780137850190195872332106988048078374540178459784690386420913824314718575423536341046262717480960 : Int) = (-15758836724258581902723652830114028120416263844949895163696829684386636170295221295454327978307692392047807621434541281912393510086441774083216366351282063192597 : Int) * 2127567305372640436133784689124484025431413714171493482541632976440338274574951117693875602854926442763922717224297390760337178004951906495 * 13238040619656895204297579807777243110977155076435796738526006135299585489741741786018172262244530480840572819167153431582500627202452352535767815644516332863488 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS004G033082E2LogY * q11EdgeS004G033082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS004G033082E2LogY) * q11EdgeS004G033082E2LogP6) / ((1 : Rat) - (q11EdgeS004G033082E2LogY ^ 2))))) = N3.frac (-15758836724258581902723652830114028120416263844949895163696829684386636170295221295454327978307692392047807621434541281912393510086441774083216366351282063192597) (1698881879522634884551522741998079532575401568142593914777504120696780137850190195872332106988048078374540178459784690386420913824314718575423536341046262717480960) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (1698881879522634884551522741998079532575401568142593914777504120696780137850190195872332106988048078374540178459784690386420913824314718575423536341046262717480960 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1089359709887 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (1698881879522634884551522741998079532575401568142593914777504120696780137850190195872332106988048078374540178459784690386420913824314718575423536341046262717480960 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-15758836724258581902723652830114028120416263844949895163696829684386636170295221295454327978307692392047807621434541281912393510086441774083216366351282063192597 : Int) * 1089359709887 + (1 : Int) * 1698881879522634884551522741998079532575401568142593914777504120696780137850190195872332106988048078374540178459784690386420913824314718575423536341046262717480960) * (1698881879522634884551522741998079532575401568142593914777504120696780137850190195872332106988048078374540178459784690386420913824314718575423536341046262717480960 : Int) = (-15758836722699058575301472859321617339318418808217760048021103818915752229218503832503674819686876579140425297525137306377492059011236525491993076418674065322517 : Int) * 1698881879522634884551522741998079532575401568142593914777504120696780137850190195872332106988048078374540178459784690386420913824314718575423536341046262717480960 * 1089359709887 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS004G033082E2LogY * q11EdgeS004G033082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS004G033082E2LogY) * q11EdgeS004G033082E2LogP6) / ((1 : Rat) - (q11EdgeS004G033082E2LogY ^ 2))))) + ((q11EdgeS004G033082E2LogUp - q11EdgeS004G033082E2LogDown) / q11EdgeS004G033082E2LogDown)) = N3.frac (-15758836722699058575301472859321617339318418808217760048021103818915752229218503832503674819686876579140425297525137306377492059011236525491993076418674065322517) (1698881879522634884551522741998079532575401568142593914777504120696780137850190195872332106988048078374540178459784690386420913824314718575423536341046262717480960) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (0 : Int) * (693147180559945309418 : Int) * (1 : Int) = (0 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS004G033082E2LogK : Rat) * L2.hi) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (1698881879522634884551522741998079532575401568142593914777504120696780137850190195872332106988048078374540178459784690386420913824314718575423536341046262717480960 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (1698881879522634884551522741998079532575401568142593914777504120696780137850190195872332106988048078374540178459784690386420913824314718575423536341046262717480960 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-15758836722699058575301472859321617339318418808217760048021103818915752229218503832503674819686876579140425297525137306377492059011236525491993076418674065322517 : Int) * 1 + (0 : Int) * 1698881879522634884551522741998079532575401568142593914777504120696780137850190195872332106988048078374540178459784690386420913824314718575423536341046262717480960) * (1698881879522634884551522741998079532575401568142593914777504120696780137850190195872332106988048078374540178459784690386420913824314718575423536341046262717480960 : Int) = (-15758836722699058575301472859321617339318418808217760048021103818915752229218503832503674819686876579140425297525137306377492059011236525491993076418674065322517 : Int) * 1698881879522634884551522741998079532575401568142593914777504120696780137850190195872332106988048078374540178459784690386420913824314718575423536341046262717480960 * 1 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS004G033082E2LogY * q11EdgeS004G033082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS004G033082E2LogY) * q11EdgeS004G033082E2LogP6) / ((1 : Rat) - (q11EdgeS004G033082E2LogY ^ 2))))) + ((q11EdgeS004G033082E2LogUp - q11EdgeS004G033082E2LogDown) / q11EdgeS004G033082E2LogDown)) + ((q11EdgeS004G033082E2LogK : Rat) * L2.hi)) = N3.frac (-15758836722699058575301472859321617339318418808217760048021103818915752229218503832503674819686876579140425297525137306377492059011236525491993076418674065322517) (1698881879522634884551522741998079532575401568142593914777504120696780137850190195872332106988048078374540178459784690386420913824314718575423536341046262717480960) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (5096645638567904653654568225994238597726204704427781744332512362090340413550570587616996320964144235123620535379354071159262741472944155726270609023138788152442880 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (-10199075303 : Int) * 5096645638567904653654568225994238597726204704427781744332512362090340413550570587616996320964144235123620535379354071159262741472944155726270609023138788152442880 ≤ (-47276510172775745708170958499709417781448393562863333073506750608601373557701100555161716877143276736212513740226181139960661261159796900049958535987194079209921 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4823297477743779043160716734481124535607660004619722629950009459569049689850188197680609003971689806754353407642563262381625246142503911158078132663999457807826944 rfl
  have hInt115 : (-47276510172775745708170958499709417781448393562863333073506750608601373557701100555161716877143276736212513740226181139960661261159796900049958535987194079209921 : Int) * 1099511627776 < ((-10199075303 : Int)+1) * 5096645638567904653654568225994238597726204704427781744332512362090340413550570587616996320964144235123620535379354071159262741472944155726270609023138788152442880 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 273348160824125610493851491513114062118544699808059114382502902521290723700382389936387316992454428369267127736790808777637495330440244568192476359139330344615935 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS004G033082E2LogY * q11EdgeS004G033082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS004G033082E2LogY) * q11EdgeS004G033082E2LogP6) / ((1 : Rat) - (q11EdgeS004G033082E2LogY ^ 2))))) + ((q11EdgeS004G033082E2LogK : Rat) * L2.lo))) = N3.frac (-10199075303) 1099511627776 := root129_rdn_cert (-10199075303 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (1698881879522634884551522741998079532575401568142593914777504120696780137850190195872332106988048078374540178459784690386420913824314718575423536341046262717480960 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((-10199075301 : Int)-1) * 1698881879522634884551522741998079532575401568142593914777504120696780137850190195872332106988048078374540178459784690386420913824314718575423536341046262717480960 < (-15758836722699058575301472859321617339318418808217760048021103818915752229218503832503674819686876579140425297525137306377492059011236525491993076418674065322517 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1623597978680563050920934556262501796173196294550471315065408661916492385468634779027721807182433533969069611944842058629880092079434986977846104874907441695817727 rfl
  have hInt119 : (-15758836722699058575301472859321617339318418808217760048021103818915752229218503832503674819686876579140425297525137306377492059011236525491993076418674065322517 : Int) * 1099511627776 ≤ (-10199075301 : Int) * 1698881879522634884551522741998079532575401568142593914777504120696780137850190195872332106988048078374540178459784690386420913824314718575423536341046262717480960 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 75283900842071833630588185735577736402205273592122599712095458780287752381555416844610299805614544405470566514942631756540821744879731597577431466138821021663232 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS004G033082E2LogY * q11EdgeS004G033082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS004G033082E2LogY) * q11EdgeS004G033082E2LogP6) / ((1 : Rat) - (q11EdgeS004G033082E2LogY ^ 2))))) + ((q11EdgeS004G033082E2LogUp - q11EdgeS004G033082E2LogDown) / q11EdgeS004G033082E2LogDown)) + ((q11EdgeS004G033082E2LogK : Rat) * L2.hi))) = N3.frac (-10199075301) 1099511627776 := root129_rup_cert (-10199075301 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS004G033082E2LogPositive.lo = N3.frac (-10199075303) (1099511627776) := rfl
  have hBridge122 : q11EdgeS004G033082E2LogPositive.hi = N3.frac (-10199075301) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (-10199075303 : Int) * 1099511627776 = (-10199075303 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS004G033082E2LogY * q11EdgeS004G033082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS004G033082E2LogY) * q11EdgeS004G033082E2LogP6) / ((1 : Rat) - (q11EdgeS004G033082E2LogY ^ 2))))) + ((q11EdgeS004G033082E2LogK : Rat) * L2.lo))) = q11EdgeS004G033082E2LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (-10199075301 : Int) * 1099511627776 = (-10199075301 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS004G033082E2LogY * q11EdgeS004G033082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS004G033082E2LogY) * q11EdgeS004G033082E2LogP6) / ((1 : Rat) - (q11EdgeS004G033082E2LogY ^ 2))))) + ((q11EdgeS004G033082E2LogUp - q11EdgeS004G033082E2LogDown) / q11EdgeS004G033082E2LogDown)) + ((q11EdgeS004G033082E2LogK : Rat) * L2.hi))) = q11EdgeS004G033082E2LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS004G033082E2LogValue : QI := ⟨((-10199075303 : Rat) / 1099511627776), ((-10199075301 : Rat) / 1099511627776)⟩
theorem q11EdgeS004G033082E2LogValue_exact : logI q11EdgeS004G033082E2LogArgument = q11EdgeS004G033082E2LogValue := by
  refine q11LogI082_exact q11EdgeS004G033082E2LogArgument q11EdgeS004G033082E2LogK q11EdgeS004G033082E2LogPositive q11EdgeS004G033082E2LogValue q11EdgeS004G033082E2LogK_exact q11EdgeS004G033082E2LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G033082E2LogArgument = N3.frac (166504342264658647725289562230441810700561) (168056022940427598817413414601914025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (168056022940427598817413414601914025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 168056022940427598817413414601914024999999 rfl
  have hInt7 : (0 : Int) * 168056022940427598817413414601914025000000 < (166504342264658647725289562230441810700561 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 166504342264658647725289562230441810700560 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G033082E2LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G033082E2LogPositive.lo = N3.frac (-10199075303) (1099511627776) := rfl
  have hBridge10 : q11EdgeS004G033082E2LogPositive.hi = N3.frac (-10199075301) (1099511627776) := rfl
  have hBridge11 : q11EdgeS004G033082E2LogValue.lo = N3.frac (-10199075303) (1099511627776) := rfl
  have hBridge12 : q11EdgeS004G033082E2LogValue.hi = N3.frac (-10199075301) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (-10199075303 : Int) * 1099511627776 = (-10199075303 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS004G033082E2LogPositive.lo = q11EdgeS004G033082E2LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (-10199075301 : Int) * 1099511627776 = (-10199075301 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS004G033082E2LogPositive.hi = q11EdgeS004G033082E2LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G033082E2AtanMagnitude : Rat := ((82529176025870112919 : Rat) / 399616412787500000000)
def q11EdgeS004G033082E2AtanReduced : Rat := ((82529176025870112919 : Rat) / 399616412787500000000)
def q11EdgeS004G033082E2AtanRatio : Rat := ((-69499708684019548324 : Rat) / 1680994827175870112919)
def q11EdgeS004G033082E2AtanDown : Rat := ((-22729319743 : Rat) / 549755813888)
def q11EdgeS004G033082E2AtanUp : Rat := ((-45458639485 : Rat) / 1099511627776)
def q11EdgeS004G033082E2AtanIndex : Nat := 1
theorem q11EdgeS004G033082E2AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G033082E2AtanArgument = q11EdgeS004G033082E2AtanMagnitude := by
  have hBridge1 : q11EdgeS004G033082E2AtanArgument = N3.frac (-82529176025870112919) (399616412787500000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (399616412787500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 399616412787499999999 rfl
  have hInt4 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt5 : (-82529176025870112919 : Int) * 1 < (0 : Int) * 399616412787500000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 82529176025870112918 rfl
  have hBridge6 : q11EdgeS004G033082E2AtanArgument < (0 : Rat) := by simpa only [hBridge1, hBridge2] using N3.lt hInt3 hInt4 hInt5
  have hBridge7 : (-q11EdgeS004G033082E2AtanArgument) = N3.frac (82529176025870112919) (399616412787500000000) := (congrArg (fun a : Rat => -a) hBridge1).trans (N3.neg (-82529176025870112919) (399616412787500000000))
  have hBridge8 : q11EdgeS004G033082E2AtanMagnitude = N3.frac (82529176025870112919) (399616412787500000000) := rfl
  have hInt9 : (399616412787500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (399616412787500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (82529176025870112919 : Int) * 399616412787500000000 = (82529176025870112919 : Int) * 399616412787500000000 := rfl
  have hBridge12 : (-q11EdgeS004G033082E2AtanArgument) = q11EdgeS004G033082E2AtanMagnitude := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  simp only [q11AtanMagnitude082, if_pos hBridge6]; exact hBridge12
theorem q11EdgeS004G033082E2AtanReduced_exact : q11AtanPArg082 q11EdgeS004G033082E2AtanMagnitude = q11EdgeS004G033082E2AtanReduced := by
  have hBridge1 : q11EdgeS004G033082E2AtanMagnitude = N3.frac (82529176025870112919) (399616412787500000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (399616412787500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 399616412787499999999 rfl
  have hInt4 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt5 : (82529176025870112919 : Int) * 1 ≤ (1 : Int) * 399616412787500000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 317087236761629887081 rfl
  have hBridge6 : q11EdgeS004G033082E2AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge1, hBridge2] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G033082E2AtanReduced = N3.frac (82529176025870112919) (399616412787500000000) := rfl
  have hInt8 : (399616412787500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (399616412787500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (82529176025870112919 : Int) * 399616412787500000000 = (82529176025870112919 : Int) * 399616412787500000000 := rfl
  have hBridge11 : q11EdgeS004G033082E2AtanMagnitude = q11EdgeS004G033082E2AtanReduced := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanPArg082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G033082E2AtanIndex_exact : atIdx q11EdgeS004G033082E2AtanReduced = q11EdgeS004G033082E2AtanIndex := by
  have hBridge1 : q11EdgeS004G033082E2AtanReduced = N3.frac (82529176025870112919) (399616412787500000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (399616412787500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 399616412787499999999 rfl
  have hInt12 : (1 : Int) * 399616412787500000000 ≤ (82529176025870112919 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 260616995419460903352 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS004G033082E2AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (399616412787500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 399616412787499999999 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (82529176025870112919 : Int) * 8 < (3 : Int) * 399616412787500000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 538615830155539096647 rfl
  have hBridge25 : q11EdgeS004G033082E2AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS004G033082E2AtanIndex]
theorem q11EdgeS004G033082E2AtanRatio_exact : (q11EdgeS004G033082E2AtanReduced - (q11EdgeS004G033082E2AtanIndex : Rat) / 4) / (1 + q11EdgeS004G033082E2AtanReduced * ((q11EdgeS004G033082E2AtanIndex : Rat) / 4)) = q11EdgeS004G033082E2AtanRatio := by
  have hBridge1 : q11EdgeS004G033082E2AtanReduced = N3.frac (82529176025870112919) (399616412787500000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS004G033082E2AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS004G033082E2AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS004G033082E2AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G033082E2AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (399616412787500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (399616412787500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((82529176025870112919 : Int) * 4 - (1 : Int) * 399616412787500000000) * (399616412787500000000 : Int) = (-17374927171004887081 : Int) * 399616412787500000000 * 4 := rfl
  have hBridge16 : (q11EdgeS004G033082E2AtanReduced - ((q11EdgeS004G033082E2AtanIndex : Rat) / (4 : Rat))) = N3.frac (-17374927171004887081) (399616412787500000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (399616412787500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1598465651150000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (82529176025870112919 : Int) * (1 : Int) * (1598465651150000000000 : Int) = (82529176025870112919 : Int) * 399616412787500000000 * 4 := rfl
  have hBridge22 : (q11EdgeS004G033082E2AtanReduced * ((q11EdgeS004G033082E2AtanIndex : Rat) / (4 : Rat))) = N3.frac (82529176025870112919) (1598465651150000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1598465651150000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1598465651150000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1598465651150000000000 + (82529176025870112919 : Int) * 1) * (1598465651150000000000 : Int) = (1680994827175870112919 : Int) * 1 * 1598465651150000000000 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G033082E2AtanReduced * ((q11EdgeS004G033082E2AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1680994827175870112919) (1598465651150000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (399616412787500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1598465651150000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1680994827175870112919 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1680994827175870112919 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-17374927171004887081 : Int) * 1598465651150000000000 * (1680994827175870112919 : Int) = (-69499708684019548324 : Int) * 399616412787500000000 * (1680994827175870112919 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G033082E2AtanReduced - ((q11EdgeS004G033082E2AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G033082E2AtanReduced * ((q11EdgeS004G033082E2AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-69499708684019548324) (1680994827175870112919) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G033082E2AtanRatio = N3.frac (-69499708684019548324) (1680994827175870112919) := rfl
  have hInt35 : (1680994827175870112919 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (1680994827175870112919 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-69499708684019548324 : Int) * 1680994827175870112919 = (-69499708684019548324 : Int) * 1680994827175870112919 := rfl
  have hBridge38 : ((q11EdgeS004G033082E2AtanReduced - ((q11EdgeS004G033082E2AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G033082E2AtanReduced * ((q11EdgeS004G033082E2AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G033082E2AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G033082E2AtanDown_exact : rdn q11EdgeS004G033082E2AtanRatio = q11EdgeS004G033082E2AtanDown := by
  have hBridge1 : q11EdgeS004G033082E2AtanRatio = N3.frac (-69499708684019548324) (1680994827175870112919) := rfl
  have hInt2 : 0 < (1680994827175870112919 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-45458639486 : Int) * 1680994827175870112919 ≤ (-69499708684019548324 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1294618565221399472210 rfl
  have hInt4 : (-69499708684019548324 : Int) * 1099511627776 < ((-45458639486 : Int)+1) * 1680994827175870112919 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 386376261954470640708 rfl
  have hBridge5 : (rdn q11EdgeS004G033082E2AtanRatio) = N3.frac (-45458639486) 1099511627776 := root129_rdn_cert (-45458639486 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G033082E2AtanDown = N3.frac (-22729319743) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-45458639486 : Int) * 549755813888 = (-22729319743 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G033082E2AtanRatio) = q11EdgeS004G033082E2AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G033082E2AtanUp_exact : rup q11EdgeS004G033082E2AtanRatio = q11EdgeS004G033082E2AtanUp := by
  have hBridge1 : q11EdgeS004G033082E2AtanRatio = N3.frac (-69499708684019548324) (1680994827175870112919) := rfl
  have hInt2 : 0 < (1680994827175870112919 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-45458639485 : Int)-1) * 1680994827175870112919 < (-69499708684019548324 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1294618565221399472209 rfl
  have hInt4 : (-69499708684019548324 : Int) * 1099511627776 ≤ (-45458639485 : Int) * 1680994827175870112919 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 386376261954470640709 rfl
  have hBridge5 : (rup q11EdgeS004G033082E2AtanRatio) = N3.frac (-45458639485) 1099511627776 := root129_rup_cert (-45458639485 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G033082E2AtanUp = N3.frac (-45458639485) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-45458639485 : Int) * 1099511627776 = (-45458639485 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G033082E2AtanRatio) = q11EdgeS004G033082E2AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G033082E2AtanH0 : Rat := ((8732815322178383024204181198768922365071506547697613130109329021759981978602959727080854771214591404186269544551084484677 : Rat) / (3465 * 2 ^ 390))
def q11EdgeS004G033082E2AtanH1 : Rat := ((9627100985448123200122901756056918020069325998227402939176952077520426131711885734700092235223867 : Rat) / (3465 * 2 ^ 312))
def q11EdgeS004G033082E2AtanH2 : Rat := ((19108312716378698443079803364867655711284181998565401290364596828125376837 : Rat) / (3465 * 2 ^ 234))
def q11EdgeS004G033082E2AtanH3 : Rat := ((9031035460895190746122386594816474442353882756415 : Rat) / (693 * 2 ^ 156))
def q11EdgeS004G033082E2AtanH4 : Rat := ((3319896406156414464167543 : Rat) / (99 * 2 ^ 78))
def q11EdgeS004G033082E2AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G033082E2AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G033082E2AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G033082E2AtanP1 : Rat := ((516621975979529586049 : Rat) / (1 * 2 ^ 78))
def q11EdgeS004G033082E2AtanP2 : Rat := ((266898266064993644590611863495325295430401 : Rat) / (1 * 2 ^ 156))
def q11EdgeS004G033082E2AtanP3 : Rat := ((137885509600007243106689056193043224113916720541514322820075649 : Rat) / (1 * 2 ^ 234))
def q11EdgeS004G033082E2AtanP4 : Rat := ((71234684428500138088733346329032811657829410301549379038184191187340029771835020801 : Rat) / (1 * 2 ^ 312))
def q11EdgeS004G033082E2AtanP5 : Rat := ((36801403427729968577754033028860243758890917916804009461264756777586759735635260992191595819324834405249 : Rat) / (1 * 2 ^ 390))
def q11EdgeS004G033082E2AtanP6 : Rat := ((19012413757653689598913815416304196372599398063161829646189953452987654254816592338456509684310849991187662786414026082771201 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS004G033082E2AtanH6_exact : hsum (-q11EdgeS004G033082E2AtanDown ^ 2) 6 0 = q11EdgeS004G033082E2AtanH6 := by
  have hBridge1 : q11EdgeS004G033082E2AtanDown = N3.frac (-22729319743) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-22729319743 : Int) * (-22729319743 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (516621975979529586049 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G033082E2AtanDown * q11EdgeS004G033082E2AtanDown) = N3.frac (516621975979529586049) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G033082E2AtanDown ^ 2) = (q11EdgeS004G033082E2AtanDown * q11EdgeS004G033082E2AtanDown) := pow_two q11EdgeS004G033082E2AtanDown
  have hBridge8 : (q11EdgeS004G033082E2AtanDown ^ 2) = N3.frac (516621975979529586049) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G033082E2AtanDown ^ 2)) = N3.frac (-516621975979529586049) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (516621975979529586049) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G033082E2AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G033082E2AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G033082E2AtanH5_exact : hsum (-q11EdgeS004G033082E2AtanDown ^ 2) 5 1 = q11EdgeS004G033082E2AtanH5 := by
  have hBridge1 : q11EdgeS004G033082E2AtanDown = N3.frac (-22729319743) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-22729319743 : Int) * (-22729319743 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (516621975979529586049 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G033082E2AtanDown * q11EdgeS004G033082E2AtanDown) = N3.frac (516621975979529586049) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G033082E2AtanDown ^ 2) = (q11EdgeS004G033082E2AtanDown * q11EdgeS004G033082E2AtanDown) := pow_two q11EdgeS004G033082E2AtanDown
  have hBridge8 : (q11EdgeS004G033082E2AtanDown ^ 2) = N3.frac (516621975979529586049) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G033082E2AtanDown ^ 2)) = N3.frac (-516621975979529586049) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (516621975979529586049) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G033082E2AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G033082E2AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-516621975979529586049 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G033082E2AtanDown ^ 2)) * q11EdgeS004G033082E2AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G033082E2AtanDown ^ 2)) * q11EdgeS004G033082E2AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G033082E2AtanDown ^ 2)) * q11EdgeS004G033082E2AtanH6)) = q11EdgeS004G033082E2AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G033082E2AtanDown ^ 2) 5 0 q11EdgeS004G033082E2AtanH6 q11EdgeS004G033082E2AtanH5 q11EdgeS004G033082E2AtanH6_exact hBridge33
private theorem root158SharedFracBridge_7093c43fe3cf9ef1 : q11EdgeS004G033082E2AtanH4 = N3.frac (3319896406156414464167543) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS004G033082E2AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G033082E2AtanH4_exact : hsum (-q11EdgeS004G033082E2AtanDown ^ 2) 4 2 = q11EdgeS004G033082E2AtanH4 := by
  have hBridge1 : q11EdgeS004G033082E2AtanDown = N3.frac (-22729319743) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-22729319743 : Int) * (-22729319743 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (516621975979529586049 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G033082E2AtanDown * q11EdgeS004G033082E2AtanDown) = N3.frac (516621975979529586049) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G033082E2AtanDown ^ 2) = (q11EdgeS004G033082E2AtanDown * q11EdgeS004G033082E2AtanDown) := pow_two q11EdgeS004G033082E2AtanDown
  have hBridge8 : (q11EdgeS004G033082E2AtanDown ^ 2) = N3.frac (516621975979529586049) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G033082E2AtanDown ^ 2)) = N3.frac (-516621975979529586049) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (516621975979529586049) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G033082E2AtanH4 = N3.frac (3319896406156414464167543) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_7093c43fe3cf9ef1
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G033082E2AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-516621975979529586049 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-516621975979529586049 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G033082E2AtanDown ^ 2)) * q11EdgeS004G033082E2AtanH5) = N3.frac (-516621975979529586049) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-516621975979529586049 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3319896406156414464167543 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G033082E2AtanDown ^ 2)) * q11EdgeS004G033082E2AtanH5)) = N3.frac (3319896406156414464167543) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3319896406156414464167543 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3319896406156414464167543 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G033082E2AtanDown ^ 2)) * q11EdgeS004G033082E2AtanH5)) = q11EdgeS004G033082E2AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G033082E2AtanDown ^ 2) 4 1 q11EdgeS004G033082E2AtanH5 q11EdgeS004G033082E2AtanH4 q11EdgeS004G033082E2AtanH5_exact hBridge33
private theorem root158SharedFracBridge_3915252dba9be1e8 : q11EdgeS004G033082E2AtanH3 = N3.frac (9031035460895190746122386594816474442353882756415) (((693 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS004G033082E2AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G033082E2AtanH3_exact : hsum (-q11EdgeS004G033082E2AtanDown ^ 2) 3 3 = q11EdgeS004G033082E2AtanH3 := by
  have hBridge1 : q11EdgeS004G033082E2AtanDown = N3.frac (-22729319743) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-22729319743 : Int) * (-22729319743 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (516621975979529586049 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G033082E2AtanDown * q11EdgeS004G033082E2AtanDown) = N3.frac (516621975979529586049) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G033082E2AtanDown ^ 2) = (q11EdgeS004G033082E2AtanDown * q11EdgeS004G033082E2AtanDown) := pow_two q11EdgeS004G033082E2AtanDown
  have hBridge8 : (q11EdgeS004G033082E2AtanDown ^ 2) = N3.frac (516621975979529586049) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G033082E2AtanDown ^ 2)) = N3.frac (-516621975979529586049) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (516621975979529586049) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G033082E2AtanH3 = N3.frac (9031035460895190746122386594816474442353882756415) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_3915252dba9be1e8
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G033082E2AtanH4 = N3.frac (3319896406156414464167543) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_7093c43fe3cf9ef1
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-516621975979529586049 : Int) * (3319896406156414464167543 : Int) * (((99 * 2 ^ 156 : Nat) : Int) : Int) = (-1715131441395865751844758230789534538171407607 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G033082E2AtanDown ^ 2)) * q11EdgeS004G033082E2AtanH4) = N3.frac (-1715131441395865751844758230789534538171407607) (((99 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 156 : Nat) : Int) + (-1715131441395865751844758230789534538171407607 : Int) * 7) * (((693 * 2 ^ 156 : Nat) : Int) : Int) = (9031035460895190746122386594816474442353882756415 : Int) * 7 * ((99 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G033082E2AtanDown ^ 2)) * q11EdgeS004G033082E2AtanH4)) = N3.frac (9031035460895190746122386594816474442353882756415) (((693 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (9031035460895190746122386594816474442353882756415 : Int) * ((693 * 2 ^ 156 : Nat) : Int) = (9031035460895190746122386594816474442353882756415 : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G033082E2AtanDown ^ 2)) * q11EdgeS004G033082E2AtanH4)) = q11EdgeS004G033082E2AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G033082E2AtanDown ^ 2) 3 2 q11EdgeS004G033082E2AtanH4 q11EdgeS004G033082E2AtanH3 q11EdgeS004G033082E2AtanH4_exact hBridge33
private theorem root158SharedFracBridge_77dc3d0e548778d0 : q11EdgeS004G033082E2AtanH2 = N3.frac (19108312716378698443079803364867655711284181998565401290364596828125376837) (((3465 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS004G033082E2AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G033082E2AtanH2_exact : hsum (-q11EdgeS004G033082E2AtanDown ^ 2) 2 4 = q11EdgeS004G033082E2AtanH2 := by
  have hBridge1 : q11EdgeS004G033082E2AtanDown = N3.frac (-22729319743) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-22729319743 : Int) * (-22729319743 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (516621975979529586049 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G033082E2AtanDown * q11EdgeS004G033082E2AtanDown) = N3.frac (516621975979529586049) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G033082E2AtanDown ^ 2) = (q11EdgeS004G033082E2AtanDown * q11EdgeS004G033082E2AtanDown) := pow_two q11EdgeS004G033082E2AtanDown
  have hBridge8 : (q11EdgeS004G033082E2AtanDown ^ 2) = N3.frac (516621975979529586049) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G033082E2AtanDown ^ 2)) = N3.frac (-516621975979529586049) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (516621975979529586049) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G033082E2AtanH2 = N3.frac (19108312716378698443079803364867655711284181998565401290364596828125376837) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_77dc3d0e548778d0
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G033082E2AtanH3 = N3.frac (9031035460895190746122386594816474442353882756415) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_3915252dba9be1e8
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-516621975979529586049 : Int) * (9031035460895190746122386594816474442353882756415 : Int) * (((693 * 2 ^ 234 : Nat) : Int) : Int) = (-4665631384948875137867977072851768582058414458182048109184064049254335 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G033082E2AtanDown ^ 2)) * q11EdgeS004G033082E2AtanH3) = N3.frac (-4665631384948875137867977072851768582058414458182048109184064049254335) (((693 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 234 : Nat) : Int) + (-4665631384948875137867977072851768582058414458182048109184064049254335 : Int) * 5) * (((3465 * 2 ^ 234 : Nat) : Int) : Int) = (19108312716378698443079803364867655711284181998565401290364596828125376837 : Int) * 5 * ((693 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G033082E2AtanDown ^ 2)) * q11EdgeS004G033082E2AtanH3)) = N3.frac (19108312716378698443079803364867655711284181998565401290364596828125376837) (((3465 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (19108312716378698443079803364867655711284181998565401290364596828125376837 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) = (19108312716378698443079803364867655711284181998565401290364596828125376837 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G033082E2AtanDown ^ 2)) * q11EdgeS004G033082E2AtanH3)) = q11EdgeS004G033082E2AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G033082E2AtanDown ^ 2) 2 3 q11EdgeS004G033082E2AtanH3 q11EdgeS004G033082E2AtanH2 q11EdgeS004G033082E2AtanH3_exact hBridge33
private theorem root158SharedFracBridge_3829cdc5a6fc8e9a : q11EdgeS004G033082E2AtanH1 = N3.frac (9627100985448123200122901756056918020069325998227402939176952077520426131711885734700092235223867) (((3465 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS004G033082E2AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G033082E2AtanH1_exact : hsum (-q11EdgeS004G033082E2AtanDown ^ 2) 1 5 = q11EdgeS004G033082E2AtanH1 := by
  have hBridge1 : q11EdgeS004G033082E2AtanDown = N3.frac (-22729319743) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-22729319743 : Int) * (-22729319743 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (516621975979529586049 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G033082E2AtanDown * q11EdgeS004G033082E2AtanDown) = N3.frac (516621975979529586049) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G033082E2AtanDown ^ 2) = (q11EdgeS004G033082E2AtanDown * q11EdgeS004G033082E2AtanDown) := pow_two q11EdgeS004G033082E2AtanDown
  have hBridge8 : (q11EdgeS004G033082E2AtanDown ^ 2) = N3.frac (516621975979529586049) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G033082E2AtanDown ^ 2)) = N3.frac (-516621975979529586049) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (516621975979529586049) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G033082E2AtanH1 = N3.frac (9627100985448123200122901756056918020069325998227402939176952077520426131711885734700092235223867) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_3829cdc5a6fc8e9a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G033082E2AtanH2 = N3.frac (19108312716378698443079803364867655711284181998565401290364596828125376837) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_77dc3d0e548778d0
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-516621975979529586049 : Int) * (19108312716378698443079803364867655711284181998565401290364596828125376837 : Int) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (-9871774273170335682762582325240934485844795998901550232552051521229271712488621848818742947013 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G033082E2AtanDown ^ 2)) * q11EdgeS004G033082E2AtanH2) = N3.frac (-9871774273170335682762582325240934485844795998901550232552051521229271712488621848818742947013) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) + (-9871774273170335682762582325240934485844795998901550232552051521229271712488621848818742947013 : Int) * 3) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (9627100985448123200122901756056918020069325998227402939176952077520426131711885734700092235223867 : Int) * 3 * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G033082E2AtanDown ^ 2)) * q11EdgeS004G033082E2AtanH2)) = N3.frac (9627100985448123200122901756056918020069325998227402939176952077520426131711885734700092235223867) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (9627100985448123200122901756056918020069325998227402939176952077520426131711885734700092235223867 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) = (9627100985448123200122901756056918020069325998227402939176952077520426131711885734700092235223867 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G033082E2AtanDown ^ 2)) * q11EdgeS004G033082E2AtanH2)) = q11EdgeS004G033082E2AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G033082E2AtanDown ^ 2) 1 4 q11EdgeS004G033082E2AtanH2 q11EdgeS004G033082E2AtanH1 q11EdgeS004G033082E2AtanH2_exact hBridge33
private theorem root158SharedFracBridge_bd16f921cd46a002 : q11EdgeS004G033082E2AtanH0 = N3.frac (8732815322178383024204181198768922365071506547697613130109329021759981978602959727080854771214591404186269544551084484677) (((3465 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS004G033082E2AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G033082E2AtanH0_exact : hsum (-q11EdgeS004G033082E2AtanDown ^ 2) 0 6 = q11EdgeS004G033082E2AtanH0 := by
  have hBridge1 : q11EdgeS004G033082E2AtanDown = N3.frac (-22729319743) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-22729319743 : Int) * (-22729319743 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (516621975979529586049 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G033082E2AtanDown * q11EdgeS004G033082E2AtanDown) = N3.frac (516621975979529586049) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G033082E2AtanDown ^ 2) = (q11EdgeS004G033082E2AtanDown * q11EdgeS004G033082E2AtanDown) := pow_two q11EdgeS004G033082E2AtanDown
  have hBridge8 : (q11EdgeS004G033082E2AtanDown ^ 2) = N3.frac (516621975979529586049) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G033082E2AtanDown ^ 2)) = N3.frac (-516621975979529586049) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (516621975979529586049) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G033082E2AtanH0 = N3.frac (8732815322178383024204181198768922365071506547697613130109329021759981978602959727080854771214591404186269544551084484677) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_bd16f921cd46a002
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G033082E2AtanH1 = N3.frac (9627100985448123200122901756056918020069325998227402939176952077520426131711885734700092235223867) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_3829cdc5a6fc8e9a
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-516621975979529586049 : Int) * (9627100985448123200122901756056918020069325998227402939176952077520426131711885734700092235223867 : Int) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (-4973571934056685910818733838925432342976432920804322974884523565549281444261698106372913468687488319008278579355031483 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G033082E2AtanDown ^ 2)) * q11EdgeS004G033082E2AtanH1) = N3.frac (-4973571934056685910818733838925432342976432920804322974884523565549281444261698106372913468687488319008278579355031483) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) + (-4973571934056685910818733838925432342976432920804322974884523565549281444261698106372913468687488319008278579355031483 : Int) * 1) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (8732815322178383024204181198768922365071506547697613130109329021759981978602959727080854771214591404186269544551084484677 : Int) * 1 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G033082E2AtanDown ^ 2)) * q11EdgeS004G033082E2AtanH1)) = N3.frac (8732815322178383024204181198768922365071506547697613130109329021759981978602959727080854771214591404186269544551084484677) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8732815322178383024204181198768922365071506547697613130109329021759981978602959727080854771214591404186269544551084484677 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) = (8732815322178383024204181198768922365071506547697613130109329021759981978602959727080854771214591404186269544551084484677 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G033082E2AtanDown ^ 2)) * q11EdgeS004G033082E2AtanH1)) = q11EdgeS004G033082E2AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G033082E2AtanDown ^ 2) 0 5 q11EdgeS004G033082E2AtanH1 q11EdgeS004G033082E2AtanH0 q11EdgeS004G033082E2AtanH1_exact hBridge33
theorem q11EdgeS004G033082E2AtanP0_exact : (q11EdgeS004G033082E2AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G033082E2AtanP0 := by
  have hBridge1 : q11EdgeS004G033082E2AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G033082E2AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_f16c388b796b521e : q11EdgeS004G033082E2AtanP1 = N3.frac (516621975979529586049) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS004G033082E2AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G033082E2AtanP1_exact : (q11EdgeS004G033082E2AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G033082E2AtanP1 := by
  have hBridge1 : q11EdgeS004G033082E2AtanP1 = N3.frac (516621975979529586049) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_f16c388b796b521e
  have hBridge2 : q11EdgeS004G033082E2AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G033082E2AtanDown = N3.frac (-22729319743) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-22729319743 : Int) * (-22729319743 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (516621975979529586049 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G033082E2AtanDown * q11EdgeS004G033082E2AtanDown) = N3.frac (516621975979529586049) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G033082E2AtanDown ^ 2) = (q11EdgeS004G033082E2AtanDown * q11EdgeS004G033082E2AtanDown) := pow_two q11EdgeS004G033082E2AtanDown
  have hBridge10 : (q11EdgeS004G033082E2AtanDown ^ 2) = N3.frac (516621975979529586049) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (516621975979529586049 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (516621975979529586049 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G033082E2AtanP0 * (q11EdgeS004G033082E2AtanDown ^ 2)) = N3.frac (516621975979529586049) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (516621975979529586049 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (516621975979529586049 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G033082E2AtanP0 * (q11EdgeS004G033082E2AtanDown ^ 2)) = q11EdgeS004G033082E2AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G033082E2AtanDown ^ 2) 0 q11EdgeS004G033082E2AtanP0 q11EdgeS004G033082E2AtanP1 q11EdgeS004G033082E2AtanP0_exact hBridge19
private theorem root158SharedFracBridge_2812334b28653d44 : q11EdgeS004G033082E2AtanP2 = N3.frac (266898266064993644590611863495325295430401) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS004G033082E2AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G033082E2AtanP2_exact : (q11EdgeS004G033082E2AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G033082E2AtanP2 := by
  have hBridge1 : q11EdgeS004G033082E2AtanP2 = N3.frac (266898266064993644590611863495325295430401) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_2812334b28653d44
  have hBridge2 : q11EdgeS004G033082E2AtanP1 = N3.frac (516621975979529586049) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_f16c388b796b521e
  have hBridge3 : q11EdgeS004G033082E2AtanDown = N3.frac (-22729319743) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-22729319743 : Int) * (-22729319743 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (516621975979529586049 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G033082E2AtanDown * q11EdgeS004G033082E2AtanDown) = N3.frac (516621975979529586049) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G033082E2AtanDown ^ 2) = (q11EdgeS004G033082E2AtanDown * q11EdgeS004G033082E2AtanDown) := pow_two q11EdgeS004G033082E2AtanDown
  have hBridge10 : (q11EdgeS004G033082E2AtanDown ^ 2) = N3.frac (516621975979529586049) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (516621975979529586049 : Int) * (516621975979529586049 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (266898266064993644590611863495325295430401 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G033082E2AtanP1 * (q11EdgeS004G033082E2AtanDown ^ 2)) = N3.frac (266898266064993644590611863495325295430401) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (266898266064993644590611863495325295430401 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (266898266064993644590611863495325295430401 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G033082E2AtanP1 * (q11EdgeS004G033082E2AtanDown ^ 2)) = q11EdgeS004G033082E2AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G033082E2AtanDown ^ 2) 1 q11EdgeS004G033082E2AtanP1 q11EdgeS004G033082E2AtanP2 q11EdgeS004G033082E2AtanP1_exact hBridge19
private theorem root158SharedFracBridge_fff380b71e70242b : q11EdgeS004G033082E2AtanP3 = N3.frac (137885509600007243106689056193043224113916720541514322820075649) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS004G033082E2AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G033082E2AtanP3_exact : (q11EdgeS004G033082E2AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G033082E2AtanP3 := by
  have hBridge1 : q11EdgeS004G033082E2AtanP3 = N3.frac (137885509600007243106689056193043224113916720541514322820075649) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_fff380b71e70242b
  have hBridge2 : q11EdgeS004G033082E2AtanP2 = N3.frac (266898266064993644590611863495325295430401) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_2812334b28653d44
  have hBridge3 : q11EdgeS004G033082E2AtanDown = N3.frac (-22729319743) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-22729319743 : Int) * (-22729319743 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (516621975979529586049 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G033082E2AtanDown * q11EdgeS004G033082E2AtanDown) = N3.frac (516621975979529586049) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G033082E2AtanDown ^ 2) = (q11EdgeS004G033082E2AtanDown * q11EdgeS004G033082E2AtanDown) := pow_two q11EdgeS004G033082E2AtanDown
  have hBridge10 : (q11EdgeS004G033082E2AtanDown ^ 2) = N3.frac (516621975979529586049) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (266898266064993644590611863495325295430401 : Int) * (516621975979529586049 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (137885509600007243106689056193043224113916720541514322820075649 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G033082E2AtanP2 * (q11EdgeS004G033082E2AtanDown ^ 2)) = N3.frac (137885509600007243106689056193043224113916720541514322820075649) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (137885509600007243106689056193043224113916720541514322820075649 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (137885509600007243106689056193043224113916720541514322820075649 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G033082E2AtanP2 * (q11EdgeS004G033082E2AtanDown ^ 2)) = q11EdgeS004G033082E2AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G033082E2AtanDown ^ 2) 2 q11EdgeS004G033082E2AtanP2 q11EdgeS004G033082E2AtanP3 q11EdgeS004G033082E2AtanP2_exact hBridge19
private theorem root158SharedFracBridge_67576d9da76168b3 : q11EdgeS004G033082E2AtanP4 = N3.frac (71234684428500138088733346329032811657829410301549379038184191187340029771835020801) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS004G033082E2AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G033082E2AtanP4_exact : (q11EdgeS004G033082E2AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G033082E2AtanP4 := by
  have hBridge1 : q11EdgeS004G033082E2AtanP4 = N3.frac (71234684428500138088733346329032811657829410301549379038184191187340029771835020801) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_67576d9da76168b3
  have hBridge2 : q11EdgeS004G033082E2AtanP3 = N3.frac (137885509600007243106689056193043224113916720541514322820075649) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_fff380b71e70242b
  have hBridge3 : q11EdgeS004G033082E2AtanDown = N3.frac (-22729319743) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-22729319743 : Int) * (-22729319743 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (516621975979529586049 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G033082E2AtanDown * q11EdgeS004G033082E2AtanDown) = N3.frac (516621975979529586049) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G033082E2AtanDown ^ 2) = (q11EdgeS004G033082E2AtanDown * q11EdgeS004G033082E2AtanDown) := pow_two q11EdgeS004G033082E2AtanDown
  have hBridge10 : (q11EdgeS004G033082E2AtanDown ^ 2) = N3.frac (516621975979529586049) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (137885509600007243106689056193043224113916720541514322820075649 : Int) * (516621975979529586049 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (71234684428500138088733346329032811657829410301549379038184191187340029771835020801 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G033082E2AtanP3 * (q11EdgeS004G033082E2AtanDown ^ 2)) = N3.frac (71234684428500138088733346329032811657829410301549379038184191187340029771835020801) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (71234684428500138088733346329032811657829410301549379038184191187340029771835020801 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (71234684428500138088733346329032811657829410301549379038184191187340029771835020801 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G033082E2AtanP3 * (q11EdgeS004G033082E2AtanDown ^ 2)) = q11EdgeS004G033082E2AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G033082E2AtanDown ^ 2) 3 q11EdgeS004G033082E2AtanP3 q11EdgeS004G033082E2AtanP4 q11EdgeS004G033082E2AtanP3_exact hBridge19
private theorem root158SharedFracBridge_3bfc1ee254469804 : q11EdgeS004G033082E2AtanP5 = N3.frac (36801403427729968577754033028860243758890917916804009461264756777586759735635260992191595819324834405249) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS004G033082E2AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G033082E2AtanP5_exact : (q11EdgeS004G033082E2AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G033082E2AtanP5 := by
  have hBridge1 : q11EdgeS004G033082E2AtanP5 = N3.frac (36801403427729968577754033028860243758890917916804009461264756777586759735635260992191595819324834405249) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_3bfc1ee254469804
  have hBridge2 : q11EdgeS004G033082E2AtanP4 = N3.frac (71234684428500138088733346329032811657829410301549379038184191187340029771835020801) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_67576d9da76168b3
  have hBridge3 : q11EdgeS004G033082E2AtanDown = N3.frac (-22729319743) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-22729319743 : Int) * (-22729319743 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (516621975979529586049 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G033082E2AtanDown * q11EdgeS004G033082E2AtanDown) = N3.frac (516621975979529586049) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G033082E2AtanDown ^ 2) = (q11EdgeS004G033082E2AtanDown * q11EdgeS004G033082E2AtanDown) := pow_two q11EdgeS004G033082E2AtanDown
  have hBridge10 : (q11EdgeS004G033082E2AtanDown ^ 2) = N3.frac (516621975979529586049) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (71234684428500138088733346329032811657829410301549379038184191187340029771835020801 : Int) * (516621975979529586049 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (36801403427729968577754033028860243758890917916804009461264756777586759735635260992191595819324834405249 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G033082E2AtanP4 * (q11EdgeS004G033082E2AtanDown ^ 2)) = N3.frac (36801403427729968577754033028860243758890917916804009461264756777586759735635260992191595819324834405249) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (36801403427729968577754033028860243758890917916804009461264756777586759735635260992191595819324834405249 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (36801403427729968577754033028860243758890917916804009461264756777586759735635260992191595819324834405249 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G033082E2AtanP4 * (q11EdgeS004G033082E2AtanDown ^ 2)) = q11EdgeS004G033082E2AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G033082E2AtanDown ^ 2) 4 q11EdgeS004G033082E2AtanP4 q11EdgeS004G033082E2AtanP5 q11EdgeS004G033082E2AtanP4_exact hBridge19
private theorem root158SharedFracBridge_96fa97a0bd9e9ea2 : q11EdgeS004G033082E2AtanP6 = N3.frac (19012413757653689598913815416304196372599398063161829646189953452987654254816592338456509684310849991187662786414026082771201) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS004G033082E2AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G033082E2AtanP6_exact : (q11EdgeS004G033082E2AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G033082E2AtanP6 := by
  have hBridge1 : q11EdgeS004G033082E2AtanP6 = N3.frac (19012413757653689598913815416304196372599398063161829646189953452987654254816592338456509684310849991187662786414026082771201) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_96fa97a0bd9e9ea2
  have hBridge2 : q11EdgeS004G033082E2AtanP5 = N3.frac (36801403427729968577754033028860243758890917916804009461264756777586759735635260992191595819324834405249) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_3bfc1ee254469804
  have hBridge3 : q11EdgeS004G033082E2AtanDown = N3.frac (-22729319743) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-22729319743 : Int) * (-22729319743 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (516621975979529586049 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G033082E2AtanDown * q11EdgeS004G033082E2AtanDown) = N3.frac (516621975979529586049) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G033082E2AtanDown ^ 2) = (q11EdgeS004G033082E2AtanDown * q11EdgeS004G033082E2AtanDown) := pow_two q11EdgeS004G033082E2AtanDown
  have hBridge10 : (q11EdgeS004G033082E2AtanDown ^ 2) = N3.frac (516621975979529586049) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (36801403427729968577754033028860243758890917916804009461264756777586759735635260992191595819324834405249 : Int) * (516621975979529586049 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (19012413757653689598913815416304196372599398063161829646189953452987654254816592338456509684310849991187662786414026082771201 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G033082E2AtanP5 * (q11EdgeS004G033082E2AtanDown ^ 2)) = N3.frac (19012413757653689598913815416304196372599398063161829646189953452987654254816592338456509684310849991187662786414026082771201) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (19012413757653689598913815416304196372599398063161829646189953452987654254816592338456509684310849991187662786414026082771201 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (19012413757653689598913815416304196372599398063161829646189953452987654254816592338456509684310849991187662786414026082771201 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G033082E2AtanP5 * (q11EdgeS004G033082E2AtanDown ^ 2)) = q11EdgeS004G033082E2AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G033082E2AtanDown ^ 2) 5 q11EdgeS004G033082E2AtanP5 q11EdgeS004G033082E2AtanP6 q11EdgeS004G033082E2AtanP5_exact hBridge19
def q11EdgeS004G033082E2AtanSeries : QI := ⟨((-59990209121843224475307933766866938970401353678475598366363609593808752533643197069326703866004785747086240584577551399860845981433271469930169954424678099 : Rat) / (3465 * 2 ^ 507)), ((-59990209120522806919890171280975846509027685217837152053098777780293565966410408482958787403438336891261480339322792202751426781537699183697387739822594349 : Rat) / (3465 * 2 ^ 507))⟩
def q11EdgeS004G033082E2AtanShifted : QI := ⟨((28197602586188962276520988085861720229719533899246062842805795009173031643685817963357034179064891905341182666752906429384049508365852860266815507094131736647709972819869 : Rat) / (330448150634765625 * 2 ^ 507)), ((28197602586314887107751284305756061330960661700121955469114911560957282547587494843385178155784676772912862368362663778462088842108383985490051427985754845421325288935523 : Rat) / (330448150634765625 * 2 ^ 507))⟩
def q11EdgeS004G033082E2AtanPositive : QI := ⟨((28197602586188962276520988085861720229719533899246062842805795009173031643685817963357034179064891905341182666752906429384049508365852860266815507094131736647709972819869 : Rat) / (330448150634765625 * 2 ^ 507)), ((28197602586314887107751284305756061330960661700121955469114911560957282547587494843385178155784676772912862368362663778462088842108383985490051427985754845421325288935523 : Rat) / (330448150634765625 * 2 ^ 507))⟩
def q11EdgeS004G033082E2AtanValue : QI := ⟨((-223924124355 : Rat) / 1099511627776), ((-223924124353 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_fed0e379b22788fc : q11EdgeS004G033082E2AtanSeries.lo = N3.frac (-59990209121843224475307933766866938970401353678475598366363609593808752533643197069326703866004785747086240584577551399860845981433271469930169954424678099) (((3465 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G033082E2AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_0dbe7c5ec1b40e7b : q11EdgeS004G033082E2AtanSeries.hi = N3.frac (-59990209120522806919890171280975846509027685217837152053098777780293565966410408482958787403438336891261480339322792202751426781537699183697387739822594349) (((3465 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G033082E2AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G033082E2AtanSeries_exact : atser q11EdgeS004G033082E2AtanRatio = q11EdgeS004G033082E2AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G033082E2AtanRatio q11EdgeS004G033082E2AtanDown q11EdgeS004G033082E2AtanUp q11EdgeS004G033082E2AtanH0 q11EdgeS004G033082E2AtanP6 q11EdgeS004G033082E2AtanSeries
    q11EdgeS004G033082E2AtanDown_exact q11EdgeS004G033082E2AtanUp_exact q11EdgeS004G033082E2AtanH0_exact q11EdgeS004G033082E2AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G033082E2AtanDown = N3.frac (-22729319743) (549755813888) := rfl
  have hBridge5 : q11EdgeS004G033082E2AtanUp = N3.frac (-45458639485) (1099511627776) := rfl
  have hBridge6 : q11EdgeS004G033082E2AtanH0 = N3.frac (8732815322178383024204181198768922365071506547697613130109329021759981978602959727080854771214591404186269544551084484677) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_bd16f921cd46a002
  have hBridge7 : q11EdgeS004G033082E2AtanP6 = N3.frac (19012413757653689598913815416304196372599398063161829646189953452987654254816592338456509684310849991187662786414026082771201) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_96fa97a0bd9e9ea2
  have hInt8 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-22729319743 : Int) * 1 < (0 : Int) * 549755813888 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 22729319742 rfl
  have hBridge11 : q11EdgeS004G033082E2AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (-22729319743 : Int) * (8732815322178383024204181198768922365071506547697613130109329021759981978602959727080854771214591404186269544551084484677 : Int) * (((3465 * 2 ^ 429 : Nat) : Int) : Int) = (-198490951714362027039860142584327874407254047381337129312169999882772034993584456082972764108683560492849069208484582649629917078011 : Int) * 549755813888 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G033082E2AtanDown * q11EdgeS004G033082E2AtanH0) = N3.frac (-198490951714362027039860142584327874407254047381337129312169999882772034993584456082972764108683560492849069208484582649629917078011) (((3465 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS004G033082E2AtanDown) = N3.frac (22729319743) (549755813888) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-22729319743) (549755813888))
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (22729319743 : Int) * (19012413757653689598913815416304196372599398063161829646189953452987654254816592338456509684310849991187662786414026082771201 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (432139231383922824357385536097260734705472482626940135581148013747243312189260725082462083714477300053813119789266715215248411041121343 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS004G033082E2AtanDown) * q11EdgeS004G033082E2AtanP6) = N3.frac (432139231383922824357385536097260734705472482626940135581148013747243312189260725082462083714477300053813119789266715215248411041121343) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (432139231383922824357385536097260734705472482626940135581148013747243312189260725082462083714477300053813119789266715215248411041121343 : Int) * 1 * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (33241479337224832642875810469020056515805575586687702737011385672864870168404671160189391054959792311831778445328208862711416233932411 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS004G033082E2AtanDown) * q11EdgeS004G033082E2AtanP6) / (13 : Rat)) = N3.frac (33241479337224832642875810469020056515805575586687702737011385672864870168404671160189391054959792311831778445328208862711416233932411) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt32 : (((3465 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt33 : ((-198490951714362027039860142584327874407254047381337129312169999882772034993584456082972764108683560492849069208484582649629917078011 : Int) * ((1 * 2 ^ 507 : Nat) : Int) - (33241479337224832642875810469020056515805575586687702737011385672864870168404671160189391054959792311831778445328208862711416233932411 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((3465 * 2 ^ 507 : Nat) : Int) : Int) = (-59990209121843224475307933766866938970401353678475598366363609593808752533643197069326703866004785747086240584577551399860845981433271469930169954424678099 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((1 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS004G033082E2AtanDown * q11EdgeS004G033082E2AtanH0) - (((-q11EdgeS004G033082E2AtanDown) * q11EdgeS004G033082E2AtanP6) / (13 : Rat))) = N3.frac (-59990209121843224475307933766866938970401353678475598366363609593808752533643197069326703866004785747086240584577551399860845981433271469930169954424678099) (((3465 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt36 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt37 : (((3465 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt38 : ((-198490951714362027039860142584327874407254047381337129312169999882772034993584456082972764108683560492849069208484582649629917078011 : Int) * ((1 * 2 ^ 507 : Nat) : Int) + (33241479337224832642875810469020056515805575586687702737011385672864870168404671160189391054959792311831778445328208862711416233932411 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((3465 * 2 ^ 507 : Nat) : Int) : Int) = (-59990209121843224244944481959898848755271987128166606711830970778062972566154294356373153598960414606973760573706190678866621355308784051340055453273069869 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((1 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS004G033082E2AtanDown * q11EdgeS004G033082E2AtanH0) + (((-q11EdgeS004G033082E2AtanDown) * q11EdgeS004G033082E2AtanP6) / (13 : Rat))) = N3.frac (-59990209121843224244944481959898848755271987128166606711830970778062972566154294356373153598960414606973760573706190678866621355308784051340055453273069869) (((3465 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-45458639485 : Int) * 549755813888 - (-22729319743 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge44 : (q11EdgeS004G033082E2AtanUp - q11EdgeS004G033082E2AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((3465 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((3465 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt48 : ((-59990209121843224244944481959898848755271987128166606711830970778062972566154294356373153598960414606973760573706190678866621355308784051340055453273069869 : Int) * 1099511627776 + (1 : Int) * ((3465 * 2 ^ 507 : Nat) : Int)) * (((3465 * 2 ^ 507 : Nat) : Int) : Int) = (-59990209120522806919890171280975846509027685217837152053098777780293565966410408482958787403438336891261480339322792202751426781537699183697387739822594349 : Int) * ((3465 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS004G033082E2AtanDown * q11EdgeS004G033082E2AtanH0) + (((-q11EdgeS004G033082E2AtanDown) * q11EdgeS004G033082E2AtanP6) / (13 : Rat))) + (q11EdgeS004G033082E2AtanUp - q11EdgeS004G033082E2AtanDown)) = N3.frac (-59990209120522806919890171280975846509027685217837152053098777780293565966410408482958787403438336891261480339322792202751426781537699183697387739822594349) (((3465 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS004G033082E2AtanSeries.lo = N3.frac (-59990209121843224475307933766866938970401353678475598366363609593808752533643197069326703866004785747086240584577551399860845981433271469930169954424678099) (((3465 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_fed0e379b22788fc
  have hBridge53 : q11EdgeS004G033082E2AtanSeries.hi = N3.frac (-59990209120522806919890171280975846509027685217837152053098777780293565966410408482958787403438336891261480339322792202751426781537699183697387739822594349) (((3465 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_0dbe7c5ec1b40e7b
  have hInt54 : (((3465 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt55 : (((3465 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt56 : (-59990209121843224475307933766866938970401353678475598366363609593808752533643197069326703866004785747086240584577551399860845981433271469930169954424678099 : Int) * ((3465 * 2 ^ 507 : Nat) : Int) = (-59990209121843224475307933766866938970401353678475598366363609593808752533643197069326703866004785747086240584577551399860845981433271469930169954424678099 : Int) * ((3465 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS004G033082E2AtanDown * q11EdgeS004G033082E2AtanH0) - (((-q11EdgeS004G033082E2AtanDown) * q11EdgeS004G033082E2AtanP6) / (13 : Rat))) = q11EdgeS004G033082E2AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((3465 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt59 : (((3465 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt60 : (-59990209120522806919890171280975846509027685217837152053098777780293565966410408482958787403438336891261480339322792202751426781537699183697387739822594349 : Int) * ((3465 * 2 ^ 507 : Nat) : Int) = (-59990209120522806919890171280975846509027685217837152053098777780293565966410408482958787403438336891261480339322792202751426781537699183697387739822594349 : Int) * ((3465 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS004G033082E2AtanDown * q11EdgeS004G033082E2AtanH0) + (((-q11EdgeS004G033082E2AtanDown) * q11EdgeS004G033082E2AtanP6) / (13 : Rat))) + (q11EdgeS004G033082E2AtanUp - q11EdgeS004G033082E2AtanDown)) = q11EdgeS004G033082E2AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_1cb687db2c6fe37d : q11EdgeS004G033082E2AtanShifted.lo = N3.frac (28197602586188962276520988085861720229719533899246062842805795009173031643685817963357034179064891905341182666752906429384049508365852860266815507094131736647709972819869) (((330448150634765625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G033082E2AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_d8b6524d695997d7 : q11EdgeS004G033082E2AtanShifted.hi = N3.frac (28197602586314887107751284305756061330960661700121955469114911560957282547587494843385178155784676772912862368362663778462088842108383985490051427985754845421325288935523) (((330448150634765625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G033082E2AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G033082E2AtanShifted_exact : atanS q11EdgeS004G033082E2AtanReduced = q11EdgeS004G033082E2AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G033082E2AtanReduced q11EdgeS004G033082E2AtanRatio q11EdgeS004G033082E2AtanIndex q11EdgeS004G033082E2AtanSeries q11EdgeS004G033082E2AtanShifted
    q11EdgeS004G033082E2AtanIndex_exact q11EdgeS004G033082E2AtanRatio_exact q11EdgeS004G033082E2AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS004G033082E2AtanSeries.lo = N3.frac (-59990209121843224475307933766866938970401353678475598366363609593808752533643197069326703866004785747086240584577551399860845981433271469930169954424678099) (((3465 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_fed0e379b22788fc
  have hBridge9 : q11EdgeS004G033082E2AtanSeries.hi = N3.frac (-59990209120522806919890171280975846509027685217837152053098777780293565966410408482958787403438336891261480339322792202751426781537699183697387739822594349) (((3465 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_0dbe7c5ec1b40e7b
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((3465 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt12 : (((330448150634765625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt13 : ((244978663126864154172 : Int) * ((3465 * 2 ^ 507 : Nat) : Int) + (-59990209121843224475307933766866938970401353678475598366363609593808752533643197069326703866004785747086240584577551399860845981433271469930169954424678099 : Int) * 1000000000000000000000) * (((330448150634765625 * 2 ^ 507 : Nat) : Int) : Int) = (28197602586188962276520988085861720229719533899246062842805795009173031643685817963357034179064891905341182666752906429384049508365852860266815507094131736647709972819869 : Int) * 1000000000000000000000 * ((3465 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS004G033082E2AtanSeries.lo) = N3.frac (28197602586188962276520988085861720229719533899246062842805795009173031643685817963357034179064891905341182666752906429384049508365852860266815507094131736647709972819869) (((330448150634765625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((3465 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt17 : (((330448150634765625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt18 : ((244978663126864154174 : Int) * ((3465 * 2 ^ 507 : Nat) : Int) + (-59990209120522806919890171280975846509027685217837152053098777780293565966410408482958787403438336891261480339322792202751426781537699183697387739822594349 : Int) * 1000000000000000000000) * (((330448150634765625 * 2 ^ 507 : Nat) : Int) : Int) = (28197602586314887107751284305756061330960661700121955469114911560957282547587494843385178155784676772912862368362663778462088842108383985490051427985754845421325288935523 : Int) * 1000000000000000000000 * ((3465 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS004G033082E2AtanSeries.hi) = N3.frac (28197602586314887107751284305756061330960661700121955469114911560957282547587494843385178155784676772912862368362663778462088842108383985490051427985754845421325288935523) (((330448150634765625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS004G033082E2AtanShifted.lo = N3.frac (28197602586188962276520988085861720229719533899246062842805795009173031643685817963357034179064891905341182666752906429384049508365852860266815507094131736647709972819869) (((330448150634765625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_1cb687db2c6fe37d
  have hBridge21 : q11EdgeS004G033082E2AtanShifted.hi = N3.frac (28197602586314887107751284305756061330960661700121955469114911560957282547587494843385178155784676772912862368362663778462088842108383985490051427985754845421325288935523) (((330448150634765625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_d8b6524d695997d7
  have hInt22 : (((330448150634765625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt23 : (((330448150634765625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt24 : (28197602586188962276520988085861720229719533899246062842805795009173031643685817963357034179064891905341182666752906429384049508365852860266815507094131736647709972819869 : Int) * ((330448150634765625 * 2 ^ 507 : Nat) : Int) = (28197602586188962276520988085861720229719533899246062842805795009173031643685817963357034179064891905341182666752906429384049508365852860266815507094131736647709972819869 : Int) * ((330448150634765625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS004G033082E2AtanSeries.lo) = q11EdgeS004G033082E2AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((330448150634765625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt27 : (((330448150634765625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt28 : (28197602586314887107751284305756061330960661700121955469114911560957282547587494843385178155784676772912862368362663778462088842108383985490051427985754845421325288935523 : Int) * ((330448150634765625 * 2 ^ 507 : Nat) : Int) = (28197602586314887107751284305756061330960661700121955469114911560957282547587494843385178155784676772912862368362663778462088842108383985490051427985754845421325288935523 : Int) * ((330448150634765625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS004G033082E2AtanSeries.hi) = q11EdgeS004G033082E2AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS004G033082E2AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_6c03a673ea529db0 : q11EdgeS004G033082E2AtanPositive.lo = N3.frac (28197602586188962276520988085861720229719533899246062842805795009173031643685817963357034179064891905341182666752906429384049508365852860266815507094131736647709972819869) (((330448150634765625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G033082E2AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_204680e390e7c351 : q11EdgeS004G033082E2AtanPositive.hi = N3.frac (28197602586314887107751284305756061330960661700121955469114911560957282547587494843385178155784676772912862368362663778462088842108383985490051427985754845421325288935523) (((330448150634765625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G033082E2AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G033082E2AtanPositive_exact : atanP q11EdgeS004G033082E2AtanMagnitude = q11EdgeS004G033082E2AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G033082E2AtanMagnitude q11EdgeS004G033082E2AtanReduced q11EdgeS004G033082E2AtanShifted q11EdgeS004G033082E2AtanPositive
    q11EdgeS004G033082E2AtanReduced_exact q11EdgeS004G033082E2AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G033082E2AtanMagnitude = N3.frac (82529176025870112919) (399616412787500000000) := rfl
  have hInt5 : 0 < (399616412787500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 399616412787499999999 rfl
  have hInt6 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt7 : (82529176025870112919 : Int) * 1 ≤ (1 : Int) * 399616412787500000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 317087236761629887081 rfl
  have hBridge8 : q11EdgeS004G033082E2AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge4, hBridge2] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G033082E2AtanShifted.lo = N3.frac (28197602586188962276520988085861720229719533899246062842805795009173031643685817963357034179064891905341182666752906429384049508365852860266815507094131736647709972819869) (((330448150634765625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_1cb687db2c6fe37d
  have hBridge10 : q11EdgeS004G033082E2AtanShifted.hi = N3.frac (28197602586314887107751284305756061330960661700121955469114911560957282547587494843385178155784676772912862368362663778462088842108383985490051427985754845421325288935523) (((330448150634765625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_d8b6524d695997d7
  have hBridge11 : q11EdgeS004G033082E2AtanPositive.lo = N3.frac (28197602586188962276520988085861720229719533899246062842805795009173031643685817963357034179064891905341182666752906429384049508365852860266815507094131736647709972819869) (((330448150634765625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_6c03a673ea529db0
  have hBridge12 : q11EdgeS004G033082E2AtanPositive.hi = N3.frac (28197602586314887107751284305756061330960661700121955469114911560957282547587494843385178155784676772912862368362663778462088842108383985490051427985754845421325288935523) (((330448150634765625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_204680e390e7c351
  have hInt13 : (((330448150634765625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt14 : (((330448150634765625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt15 : (28197602586188962276520988085861720229719533899246062842805795009173031643685817963357034179064891905341182666752906429384049508365852860266815507094131736647709972819869 : Int) * ((330448150634765625 * 2 ^ 507 : Nat) : Int) = (28197602586188962276520988085861720229719533899246062842805795009173031643685817963357034179064891905341182666752906429384049508365852860266815507094131736647709972819869 : Int) * ((330448150634765625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge16 : q11EdgeS004G033082E2AtanShifted.lo = q11EdgeS004G033082E2AtanPositive.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (((330448150634765625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt18 : (((330448150634765625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt19 : (28197602586314887107751284305756061330960661700121955469114911560957282547587494843385178155784676772912862368362663778462088842108383985490051427985754845421325288935523 : Int) * ((330448150634765625 * 2 ^ 507 : Nat) : Int) = (28197602586314887107751284305756061330960661700121955469114911560957282547587494843385178155784676772912862368362663778462088842108383985490051427985754845421325288935523 : Int) * ((330448150634765625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge20 : q11EdgeS004G033082E2AtanShifted.hi = q11EdgeS004G033082E2AtanPositive.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, q11AtanPFinish082, if_neg (not_lt_of_ge hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
theorem q11EdgeS004G033082E2AtanValue_exact : atanI q11EdgeS004G033082E2AtanArgument = q11EdgeS004G033082E2AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G033082E2AtanArgument q11EdgeS004G033082E2AtanMagnitude q11EdgeS004G033082E2AtanPositive q11EdgeS004G033082E2AtanValue
    q11EdgeS004G033082E2AtanMagnitude_exact q11EdgeS004G033082E2AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G033082E2AtanArgument = N3.frac (-82529176025870112919) (399616412787500000000) := rfl
  have hInt5 : 0 < (399616412787500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 399616412787499999999 rfl
  have hInt6 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt7 : (-82529176025870112919 : Int) * 1 < (0 : Int) * 399616412787500000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 82529176025870112918 rfl
  have hBridge8 : q11EdgeS004G033082E2AtanArgument < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G033082E2AtanPositive.lo = N3.frac (28197602586188962276520988085861720229719533899246062842805795009173031643685817963357034179064891905341182666752906429384049508365852860266815507094131736647709972819869) (((330448150634765625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_6c03a673ea529db0
  have hBridge10 : q11EdgeS004G033082E2AtanPositive.hi = N3.frac (28197602586314887107751284305756061330960661700121955469114911560957282547587494843385178155784676772912862368362663778462088842108383985490051427985754845421325288935523) (((330448150634765625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_204680e390e7c351
  have hBridge11 : (-q11EdgeS004G033082E2AtanPositive.hi) = N3.frac (-28197602586314887107751284305756061330960661700121955469114911560957282547587494843385178155784676772912862368362663778462088842108383985490051427985754845421325288935523) (((330448150634765625 * 2 ^ 507 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge10).trans (N3.neg (28197602586314887107751284305756061330960661700121955469114911560957282547587494843385178155784676772912862368362663778462088842108383985490051427985754845421325288935523) (((330448150634765625 * 2 ^ 507 : Nat) : Int)))
  have hInt12 : 0 < ((330448150634765625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 330448150634765625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt13 : (-223924124355 : Int) * ((330448150634765625 * 2 ^ 507 : Nat) : Int) ≤ (-28197602586314887107751284305756061330960661700121955469114911560957282547587494843385178155784676772912862368362663778462088842108383985490051427985754845421325288935523 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 50408294395121556366684587771066685074794159228894944290057897710743661378997726722679823279104081836516751493404715463373730447163372375625524531679371019309583960113152 rfl
  have hInt14 : (-28197602586314887107751284305756061330960661700121955469114911560957282547587494843385178155784676772912862368362663778462088842108383985490051427985754845421325288935523 : Int) * 1099511627776 < ((-223924124355 : Int)+1) * ((330448150634765625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 88047497308493331079552012564719826917767665594581856192847431762560825981136518060895993003967914068363892555691911075285178170164421654279057354272628980690416039886847 rfl
  have hBridge15 : (rdn (-q11EdgeS004G033082E2AtanPositive.hi)) = N3.frac (-223924124355) 1099511627776 := root129_rdn_cert (-223924124355 : Int) hInt12 hBridge11 hInt13 hInt14
  have hBridge16 : (-q11EdgeS004G033082E2AtanPositive.lo) = N3.frac (-28197602586188962276520988085861720229719533899246062842805795009173031643685817963357034179064891905341182666752906429384049508365852860266815507094131736647709972819869) (((330448150634765625 * 2 ^ 507 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge9).trans (N3.neg (28197602586188962276520988085861720229719533899246062842805795009173031643685817963357034179064891905341182666752906429384049508365852860266815507094131736647709972819869) (((330448150634765625 * 2 ^ 507 : Nat) : Int)))
  have hInt17 : 0 < ((330448150634765625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 330448150634765625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt18 : ((-223924124353 : Int)-1) * ((330448150634765625 * 2 ^ 507 : Nat) : Int) < (-28197602586188962276520988085861720229719533899246062842805795009173031643685817963357034179064891905341182666752906429384049508365852860266815507094131736647709972819869 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 50408318854947746383134606391893015301332234515550566607958476747171269834593130474364515764302231007078377853481769622519741406380597103343832256102654322077118974918655 rfl
  have hInt19 : (-28197602586188962276520988085861720229719533899246062842805795009173031643685817963357034179064891905341182666752906429384049508365852860266815507094131736647709972819869 : Int) * 1099511627776 ≤ (-223924124353 : Int) * ((330448150634765625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 88047472848667141063101993943893496691229590307926233874946852726133217525541114309211300518769764897802266195614856916139167210947196926560749629849345677922881025081344 rfl
  have hBridge20 : (rup (-q11EdgeS004G033082E2AtanPositive.lo)) = N3.frac (-223924124353) 1099511627776 := root129_rup_cert (-223924124353 : Int) hInt17 hBridge16 hInt18 hInt19
  have hBridge21 : q11EdgeS004G033082E2AtanValue.lo = N3.frac (-223924124355) (1099511627776) := rfl
  have hBridge22 : q11EdgeS004G033082E2AtanValue.hi = N3.frac (-223924124353) (1099511627776) := rfl
  have hInt23 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-223924124355 : Int) * 1099511627776 = (-223924124355 : Int) * 1099511627776 := rfl
  have hBridge26 : (rdn (-q11EdgeS004G033082E2AtanPositive.hi)) = q11EdgeS004G033082E2AtanValue.lo := by simpa only [hBridge15, hBridge21] using N3.eq hInt23 hInt24 hInt25
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (-223924124353 : Int) * 1099511627776 = (-223924124353 : Int) * 1099511627776 := rfl
  have hBridge30 : (rup (-q11EdgeS004G033082E2AtanPositive.lo)) = q11EdgeS004G033082E2AtanValue.hi := by simpa only [hBridge20, hBridge22] using N3.eq hInt27 hInt28 hInt29
  simp only [q11QIFields082, if_pos hBridge8, rnd, neg]
  exact ⟨hBridge26, hBridge30⟩
def q11EdgeS004G033082E2 : EV := ⟨⟨((2047699577 : Rat) / 549755813888), ((4095399157 : Rat) / 1099511627776)⟩, ⟨((-10199075303 : Rat) / 2199023255552), ((-10199075301 : Rat) / 2199023255552)⟩, ⟨((-223924124355 : Rat) / 1099511627776), ((-223924124353 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS004G033082E2AtU_exact : edge q11EdgeS004G033082E2U q11EdgeS004G033082Y = q11EdgeS004G033082E2 := by
  refine q11Edge082_exact q11EdgeS004G033082E2U q11EdgeS004G033082Y q11EdgeS004G033082E2LogArgument q11EdgeS004G033082E2AtanArgument q11EdgeS004G033082E2LogValue q11EdgeS004G033082E2AtanValue q11EdgeS004G033082E2
    q11EdgeS004G033082E2LogArgument_exact q11EdgeS004G033082E2AtanArgument_exact q11EdgeS004G033082E2LogValue_exact q11EdgeS004G033082E2AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G033082E2U = N3.frac (-82529176025870112919) (409946365931480845000) := rfl
  have hBridge5 : q11EdgeS004G033082Y = N3.frac (79923282557500000) (81989273186296169) := rfl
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
  have hInt16 : 0 < (409946365931480845000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 409946365931480844999 rfl
  have hInt17 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt18 : (-82529176025870112919 : Int) * 1 < (0 : Int) * 409946365931480845000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 82529176025870112918 rfl
  have hBridge19 : q11EdgeS004G033082E2U < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (81989273186296169 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 81989273186296168 rfl
  have hInt22 : (0 : Int) * 81989273186296169 ≤ (79923282557500000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 79923282557500000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G033082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G033082E2LogValue.lo = N3.frac (-10199075303) (1099511627776) := rfl
  have hBridge25 : q11EdgeS004G033082E2LogValue.hi = N3.frac (-10199075301) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (-10199075303 : Int) * (2199023255552 : Int) = (-10199075303 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G033082E2LogValue.lo) = N3.frac (-10199075303) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (-10199075301 : Int) * (2199023255552 : Int) = (-10199075301 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G033082E2LogValue.hi) = N3.frac (-10199075301) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G033082E2AtanValue.lo = N3.frac (-223924124355) (1099511627776) := rfl
  have hBridge37 : q11EdgeS004G033082E2AtanValue.hi = N3.frac (-223924124353) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((-10199075301 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-2209222330853 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G033082E2LogValue.hi) - (1 : Rat)) = N3.frac (-2209222330853) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (409946365931480845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (901481592212356508736227901440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (-82529176025870112919 : Int) * (-2209222330853 : Int) * (901481592212356508736227901440000 : Int) = (182325298623250298290343487589907 : Int) * 409946365931480845000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS004G033082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G033082E2LogValue.hi) - (1 : Rat))) = N3.frac (182325298623250298290343487589907) (901481592212356508736227901440000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (81989273186296169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (2817129975663614089800712192 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (79923282557500000 : Int) * (-223924124355 : Int) * (2817129975663614089800712192 : Int) = (-559273470695794763684765625 : Int) * 81989273186296169 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS004G033082Y * q11EdgeS004G033082E2AtanValue.lo) = N3.frac (-559273470695794763684765625) (2817129975663614089800712192) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (901481592212356508736227901440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2817129975663614089800712192 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (901481592212356508736227901440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((182325298623250298290343487589907 : Int) * 2817129975663614089800712192 + (-559273470695794763684765625 : Int) * 901481592212356508736227901440000) * (901481592212356508736227901440000 : Int) = (3357788000595973911218487589907 : Int) * 901481592212356508736227901440000 * 2817129975663614089800712192 := rfl
  have hBridge57 : ((q11EdgeS004G033082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G033082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS004G033082Y * q11EdgeS004G033082E2AtanValue.lo)) = N3.frac (3357788000595973911218487589907) (901481592212356508736227901440000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((-10199075303 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-2209222330855 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G033082E2LogValue.lo) - (1 : Rat)) = N3.frac (-2209222330855) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (409946365931480845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (180296318442471301747245580288000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (-82529176025870112919 : Int) * (-2209222330855 : Int) * (180296318442471301747245580288000 : Int) = (36465059724683071328479045563149 : Int) * 409946365931480845000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS004G033082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G033082E2LogValue.lo) - (1 : Rat))) = N3.frac (36465059724683071328479045563149) (180296318442471301747245580288000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (81989273186296169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (2817129975663614089800712192 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (79923282557500000 : Int) * (-223924124353 : Int) * (2817129975663614089800712192 : Int) = (-559273470690799558524921875 : Int) * 81989273186296169 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS004G033082Y * q11EdgeS004G033082E2AtanValue.hi) = N3.frac (-559273470690799558524921875) (2817129975663614089800712192) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (180296318442471301747245580288000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (2817129975663614089800712192 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (180296318442471301747245580288000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((36465059724683071328479045563149 : Int) * 2817129975663614089800712192 + (-559273470690799558524921875 : Int) * 180296318442471301747245580288000) * (180296318442471301747245580288000 : Int) = (671557600471899582884045563149 : Int) * 180296318442471301747245580288000 * 2817129975663614089800712192 := rfl
  have hBridge77 : ((q11EdgeS004G033082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G033082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS004G033082Y * q11EdgeS004G033082E2AtanValue.hi)) = N3.frac (671557600471899582884045563149) (180296318442471301747245580288000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (901481592212356508736227901440000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (4095399154 : Int) * 901481592212356508736227901440000 ≤ (3357788000595973911218487589907 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 168941899011127240854929336696832 rfl
  have hInt80 : (3357788000595973911218487589907 : Int) * 1099511627776 < ((4095399154 : Int)+1) * 901481592212356508736227901440000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 732539693201229267881298564743167 rfl
  have hBridge81 : (rdn ((q11EdgeS004G033082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G033082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS004G033082Y * q11EdgeS004G033082E2AtanValue.lo))) = N3.frac (4095399154) 1099511627776 := root129_rdn_cert (4095399154 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (180296318442471301747245580288000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((4095399157 : Int)-1) * 180296318442471301747245580288000 < (671557600471899582884045563149 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 60998772393761490961902153498623 rfl
  have hInt84 : (671557600471899582884045563149 : Int) * 1099511627776 ≤ (4095399157 : Int) * 180296318442471301747245580288000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 119297546048709810785343426789376 rfl
  have hBridge85 : (rup ((q11EdgeS004G033082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G033082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS004G033082Y * q11EdgeS004G033082E2AtanValue.hi))) = N3.frac (4095399157) 1099511627776 := root129_rup_cert (4095399157 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G033082E2.g.lo = N3.frac (2047699577) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (4095399154 : Int) * 549755813888 = (2047699577 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G033082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G033082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS004G033082Y * q11EdgeS004G033082E2AtanValue.lo))) = q11EdgeS004G033082E2.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G033082E2.g.hi = N3.frac (4095399157) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (4095399157 : Int) * 1099511627776 = (4095399157 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G033082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G033082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS004G033082Y * q11EdgeS004G033082E2AtanValue.hi))) = q11EdgeS004G033082E2.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G033082E2.l.lo = N3.frac (-10199075303) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (-10199075303 : Int) * 2199023255552 = (-10199075303 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G033082E2LogValue.lo) = q11EdgeS004G033082E2.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G033082E2.l.hi = N3.frac (-10199075301) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (-10199075301 : Int) * 2199023255552 = (-10199075301 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G033082E2LogValue.hi) = q11EdgeS004G033082E2.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G033082E2.a.lo = N3.frac (-223924124355) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (-223924124355 : Int) * 1099511627776 = (-223924124355 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS004G033082E2AtanValue.lo = q11EdgeS004G033082E2.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G033082E2.a.hi = N3.frac (-223924124353) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (-223924124353 : Int) * 1099511627776 = (-223924124353 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS004G033082E2AtanValue.hi = q11EdgeS004G033082E2.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_neg (not_le_of_gt hBridge19), if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G033082E2_exact : edge (q11EdgeS004G033082X - 2) q11EdgeS004G033082Y = q11EdgeS004G033082E2 := by
  rw [q11EdgeS004G033082E2U_exact]
  exact q11EdgeS004G033082E2AtU_exact

end Li2Lean.P0.Q11Data
end
