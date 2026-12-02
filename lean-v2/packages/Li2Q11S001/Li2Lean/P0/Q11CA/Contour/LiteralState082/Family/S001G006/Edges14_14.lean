/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S001G006.Coordinates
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
def q11EdgeS001G006082E0U : Rat := ((12031043920330355969761 : Rat) / 5006365377294567445000)
def q11EdgeS001G006082E0LogArgument : Rat := ((144912921188270226454589200872996730746397121 : Rat) / 25063694290973776644765473509653828025000000)
def q11EdgeS001G006082E0AtanArgument : Rat := ((12031043920330355969761 : Rat) / 408538095350000000000)
theorem q11EdgeS001G006082E0U_exact : q11EdgeS001G006082X = q11EdgeS001G006082E0U := by
  have hBridge1 : q11EdgeS001G006082X = N3.frac (12031043920330355969761) (5006365377294567445000) := rfl
  have hBridge2 : q11EdgeS001G006082E0U = N3.frac (12031043920330355969761) (5006365377294567445000) := rfl
  have hInt3 : (5006365377294567445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5006365377294567445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (12031043920330355969761 : Int) * 5006365377294567445000 = (12031043920330355969761 : Int) * 5006365377294567445000 := rfl
  have hBridge6 : q11EdgeS001G006082X = q11EdgeS001G006082E0U := by simpa only [hBridge1, hBridge2] using N3.eq hInt3 hInt4 hInt5
  exact hBridge6
theorem q11EdgeS001G006082E0LogArgument_exact : q11EdgeS001G006082E0U ^ 2 + q11EdgeS001G006082Y ^ 2 = q11EdgeS001G006082E0LogArgument := by
  have hBridge1 : q11EdgeS001G006082E0U = N3.frac (12031043920330355969761) (5006365377294567445000) := rfl
  have hInt2 : (5006365377294567445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5006365377294567445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25063694290973776644765473509653828025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (12031043920330355969761 : Int) * (12031043920330355969761 : Int) * (25063694290973776644765473509653828025000000 : Int) = (144746017812918020762966700872996730746397121 : Int) * 5006365377294567445000 * 5006365377294567445000 := rfl
  have hBridge6 : (q11EdgeS001G006082E0U * q11EdgeS001G006082E0U) = N3.frac (144746017812918020762966700872996730746397121) (25063694290973776644765473509653828025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G006082E0U ^ 2) = (q11EdgeS001G006082E0U * q11EdgeS001G006082E0U) := pow_two q11EdgeS001G006082E0U
  have hBridge8 : (q11EdgeS001G006082E0U ^ 2) = N3.frac (144746017812918020762966700872996730746397121) (25063694290973776644765473509653828025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G006082Y = N3.frac (81707619070000000) (1001273075458913489) := rfl
  have hInt10 : (1001273075458913489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1001273075458913489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1002547771638951065790618940386153121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (81707619070000000 : Int) * (81707619070000000 : Int) * (1002547771638951065790618940386153121 : Int) = (6676135014088227664900000000000000 : Int) * 1001273075458913489 * 1001273075458913489 := rfl
  have hBridge14 : (q11EdgeS001G006082Y * q11EdgeS001G006082Y) = N3.frac (6676135014088227664900000000000000) (1002547771638951065790618940386153121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS001G006082Y ^ 2) = (q11EdgeS001G006082Y * q11EdgeS001G006082Y) := pow_two q11EdgeS001G006082Y
  have hBridge16 : (q11EdgeS001G006082Y ^ 2) = N3.frac (6676135014088227664900000000000000) (1002547771638951065790618940386153121) := hBridge15.trans hBridge14
  have hInt17 : (25063694290973776644765473509653828025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1002547771638951065790618940386153121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (25063694290973776644765473509653828025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((144746017812918020762966700872996730746397121 : Int) * 1002547771638951065790618940386153121 + (6676135014088227664900000000000000 : Int) * 25063694290973776644765473509653828025000000) * (25063694290973776644765473509653828025000000 : Int) = (144912921188270226454589200872996730746397121 : Int) * 25063694290973776644765473509653828025000000 * 1002547771638951065790618940386153121 := rfl
  have hBridge21 : ((q11EdgeS001G006082E0U ^ 2) + (q11EdgeS001G006082Y ^ 2)) = N3.frac (144912921188270226454589200872996730746397121) (25063694290973776644765473509653828025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G006082E0LogArgument = N3.frac (144912921188270226454589200872996730746397121) (25063694290973776644765473509653828025000000) := rfl
  have hInt23 : (25063694290973776644765473509653828025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25063694290973776644765473509653828025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (144912921188270226454589200872996730746397121 : Int) * 25063694290973776644765473509653828025000000 = (144912921188270226454589200872996730746397121 : Int) * 25063694290973776644765473509653828025000000 := rfl
  have hBridge26 : ((q11EdgeS001G006082E0U ^ 2) + (q11EdgeS001G006082Y ^ 2)) = q11EdgeS001G006082E0LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G006082E0AtanArgument_exact : q11EdgeS001G006082E0U / q11EdgeS001G006082Y = q11EdgeS001G006082E0AtanArgument := by
  have hBridge1 : q11EdgeS001G006082E0U = N3.frac (12031043920330355969761) (5006365377294567445000) := rfl
  have hBridge2 : q11EdgeS001G006082Y = N3.frac (81707619070000000) (1001273075458913489) := rfl
  have hInt3 : (5006365377294567445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1001273075458913489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (408538095350000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (81707619070000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (12031043920330355969761 : Int) * 1001273075458913489 * (408538095350000000000 : Int) = (12031043920330355969761 : Int) * 5006365377294567445000 * (81707619070000000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G006082E0U / q11EdgeS001G006082Y) = N3.frac (12031043920330355969761) (408538095350000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G006082E0AtanArgument = N3.frac (12031043920330355969761) (408538095350000000000) := rfl
  have hInt10 : (408538095350000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (408538095350000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (12031043920330355969761 : Int) * 408538095350000000000 = (12031043920330355969761 : Int) * 408538095350000000000 := rfl
  have hBridge13 : (q11EdgeS001G006082E0U / q11EdgeS001G006082Y) = q11EdgeS001G006082E0AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G006082E0LogK : Int := 3
def q11EdgeS001G006082E0LogDown : Rat := ((397321320661 : Rat) / 549755813888)
def q11EdgeS001G006082E0LogUp : Rat := ((794642641323 : Rat) / 1099511627776)
def q11EdgeS001G006082E0LogY : Rat := ((-152434493227 : Rat) / 947077134549)
theorem q11EdgeS001G006082E0LogK_exact : logRed q11EdgeS001G006082E0LogArgument = q11EdgeS001G006082E0LogK := by
  have hBridge1 : q11EdgeS001G006082E0LogArgument = N3.frac (144912921188270226454589200872996730746397121) (25063694290973776644765473509653828025000000) := rfl
  have hInt2 : (25063694290973776644765473509653828025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (1552981229653241789207236567244570647929281 : Int) * 144912921188270226454589200872996730746397121 + (-8979005406264060637087601917778423745519438 : Int) * 25063694290973776644765473509653828025000000 = 1 := rfl
  have hBridge4 : q11EdgeS001G006082E0LogArgument.num = (144912921188270226454589200872996730746397121 : Int) ∧ q11EdgeS001G006082E0LogArgument.den = (25063694290973776644765473509653828025000000 : Nat) := N3.canonical hInt2 (1552981229653241789207236567244570647929281) (-8979005406264060637087601917778423745519438) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 146 ≤ 144912921188270226454589200872996730746397121 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (144912921188270226454589200872996730746397121 : Nat) < 2 ^ (146 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 144912921188270226454589200872996730746397121 = 146 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 25063694290973776644765473509653828025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (25063694290973776644765473509653828025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 25063694290973776644765473509653828025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (25063694290973776644765473509653828025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (100254777163895106579061894038615312100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (144912921188270226454589200872996730746397121 : Int) * 1 * (100254777163895106579061894038615312100000000 : Int) = (144912921188270226454589200872996730746397121 : Int) * 25063694290973776644765473509653828025000000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS001G006082E0LogArgument / pow2z (2 : Int)) = N3.frac (144912921188270226454589200872996730746397121) (100254777163895106579061894038615312100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (100254777163895106579061894038615312100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 100254777163895106579061894038615312099999999 rfl
  have hInt41 : (4 : Int) * 100254777163895106579061894038615312100000000 < (144912921188270226454589200872996730746397121 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 33719654909230253047520026464528943839191362 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS001G006082E0LogArgument / pow2z (2 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (146 : Int) - 144 = 2 := rfl
  have he : (Nat.log2 q11EdgeS001G006082E0LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G006082E0LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 144912921188270226454589200872996730746397121 : Int) - (Nat.log2 25063694290973776644765473509653828025000000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS001G006082E0LogArgument (2) he hBridge42
theorem q11EdgeS001G006082E0LogDown_exact : rdn (q11EdgeS001G006082E0LogArgument / pow2z q11EdgeS001G006082E0LogK) = q11EdgeS001G006082E0LogDown := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G006082E0LogK = pow2z (3 : Int) := by simp only [q11EdgeS001G006082E0LogK]
  have hBridge8 : pow2z q11EdgeS001G006082E0LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G006082E0LogArgument = N3.frac (144912921188270226454589200872996730746397121) (25063694290973776644765473509653828025000000) := rfl
  have hInt10 : (25063694290973776644765473509653828025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (200509554327790213158123788077230624200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (144912921188270226454589200872996730746397121 : Int) * 1 * (200509554327790213158123788077230624200000000 : Int) = (144912921188270226454589200872996730746397121 : Int) * 25063694290973776644765473509653828025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS001G006082E0LogArgument / pow2z q11EdgeS001G006082E0LogK) = N3.frac (144912921188270226454589200872996730746397121) (200509554327790213158123788077230624200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (200509554327790213158123788077230624200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (794642641322 : Int) * 200509554327790213158123788077230624200000000 ≤ (144912921188270226454589200872996730746397121 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 157925675368623397728960724862712765630032896 rfl
  have hInt18 : (144912921188270226454589200872996730746397121 : Int) * 1099511627776 < ((794642641322 : Int)+1) * 200509554327790213158123788077230624200000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 42583878959166815429163063214517858569967103 rfl
  have hBridge19 : (rdn (q11EdgeS001G006082E0LogArgument / pow2z q11EdgeS001G006082E0LogK)) = N3.frac (794642641322) 1099511627776 := root129_rdn_cert (794642641322 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G006082E0LogDown = N3.frac (397321320661) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (794642641322 : Int) * 549755813888 = (397321320661 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS001G006082E0LogArgument / pow2z q11EdgeS001G006082E0LogK)) = q11EdgeS001G006082E0LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G006082E0LogUp_exact : rup (q11EdgeS001G006082E0LogArgument / pow2z q11EdgeS001G006082E0LogK) = q11EdgeS001G006082E0LogUp := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G006082E0LogK = pow2z (3 : Int) := by simp only [q11EdgeS001G006082E0LogK]
  have hBridge8 : pow2z q11EdgeS001G006082E0LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G006082E0LogArgument = N3.frac (144912921188270226454589200872996730746397121) (25063694290973776644765473509653828025000000) := rfl
  have hInt10 : (25063694290973776644765473509653828025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (200509554327790213158123788077230624200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (144912921188270226454589200872996730746397121 : Int) * 1 * (200509554327790213158123788077230624200000000 : Int) = (144912921188270226454589200872996730746397121 : Int) * 25063694290973776644765473509653828025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS001G006082E0LogArgument / pow2z q11EdgeS001G006082E0LogK) = N3.frac (144912921188270226454589200872996730746397121) (200509554327790213158123788077230624200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (200509554327790213158123788077230624200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((794642641323 : Int)-1) * 200509554327790213158123788077230624200000000 < (144912921188270226454589200872996730746397121 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 157925675368623397728960724862712765630032895 rfl
  have hInt18 : (144912921188270226454589200872996730746397121 : Int) * 1099511627776 ≤ (794642641323 : Int) * 200509554327790213158123788077230624200000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 42583878959166815429163063214517858569967104 rfl
  have hBridge19 : (rup (q11EdgeS001G006082E0LogArgument / pow2z q11EdgeS001G006082E0LogK)) = N3.frac (794642641323) 1099511627776 := root129_rup_cert (794642641323 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G006082E0LogUp = N3.frac (794642641323) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (794642641323 : Int) * 1099511627776 = (794642641323 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS001G006082E0LogArgument / pow2z q11EdgeS001G006082E0LogK)) = q11EdgeS001G006082E0LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G006082E0LogY_exact : logCoordinate q11EdgeS001G006082E0LogDown = q11EdgeS001G006082E0LogY := by
  have hBridge1 : q11EdgeS001G006082E0LogDown = N3.frac (397321320661) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((397321320661 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-152434493227 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS001G006082E0LogDown - (1 : Rat)) = N3.frac (-152434493227) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((397321320661 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (947077134549 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS001G006082E0LogDown + (1 : Rat)) = N3.frac (947077134549) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (947077134549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (947077134549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-152434493227 : Int) * 549755813888 * (947077134549 : Int) = (-152434493227 : Int) * 549755813888 * (947077134549 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G006082E0LogDown - (1 : Rat)) / (q11EdgeS001G006082E0LogDown + (1 : Rat))) = N3.frac (-152434493227) (947077134549) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G006082E0LogDown = ((q11EdgeS001G006082E0LogDown - (1 : Rat)) / (q11EdgeS001G006082E0LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G006082E0LogDown = N3.frac (-152434493227) (947077134549) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G006082E0LogY = N3.frac (-152434493227) (947077134549) := rfl
  have hInt23 : (947077134549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (947077134549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-152434493227 : Int) * 947077134549 = (-152434493227 : Int) * 947077134549 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G006082E0LogDown = q11EdgeS001G006082E0LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G006082E0LogH0 : Rat := ((3579041330628647325171349388901640886779811601891363846717772168780103826678530811239928834377312600015908930299756229844 : Rat) / 3547918989765080193026869224907350749977108266098309037613539624196392250856092763740037121636498859353762317247261353895)
def q11EdgeS001G006082E0LogH1 : Rat := ((1339385991575655501496749023772273832082911477989038805880783072368526326936690570444102610136981 : Rat) / 3955514601086359913177934381501102008324348759071331240714442187401846087133602978650443054460895)
def q11EdgeS001G006082E0LogH2 : Rat := ((898643383832443944597575790167615544081886012443932384783001301805907104 : Rat) / 4409936022931393457580377423208245347654972643843478149429953220193767895)
def q11EdgeS001G006082E0LogH3 : Rat := ((143363593717352000287906931705694463325973561145 : Rat) / 983312549067916418570882756023383290481519854979)
def q11EdgeS001G006082E0LogH4 : Rat := ((124390525421843727452212 : Rat) / 1096278454071221238196379)
def q11EdgeS001G006082E0LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G006082E0LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G006082E0LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G006082E0LogP1 : Rat := ((23236274725372308873529 : Rat) / 896955098785544649433401)
def q11EdgeS001G006082E0LogP2 : Rat := ((539924463112975968160888862406358432916913841 : Rat) / 804528449237386160648904073110040874030334426801)
def q11EdgeS001G006082E0LogP3 : Rat := ((12545833155842256977161608802435697836275766693037274630793858614889 : Rat) / 721625894661500747604061760161349238707177341719841878997628708758980201)
def q11EdgeS001G006082E0LogP4 : Rat := ((291518425867835346895109602656758103323811991112299711356484568863767850256445615817373281 : Rat) / 647266025632313440338207444245634874089438887848036021207817812483938450621862305597345227093601)
def q11EdgeS001G006082E0LogP5 : Rat := ((6773802230973103558268243558554188370586159454822185452750680717613455485564572666945834206187039675836812778649 : Rat) / 580568561961558577040760418621202849996254079906996024336761029413955095594633361339278801722336176985161106458642767001)
def q11EdgeS001G006082E0LogP6 : Rat := ((157397929574230885043917775829052656151638830599062332229076544718137934811599289177463062079485215468383818657068811432573481612482321 : Rat) / 520743931846011373180482090496027077783197840824834448801175533208363359928124333073827491350944244066588464344472837045425095218471561510000401)
theorem q11EdgeS001G006082E0LogH6_exact : hsum (q11EdgeS001G006082E0LogY ^ 2) 6 0 = q11EdgeS001G006082E0LogH6 := by
  have hBridge1 : q11EdgeS001G006082E0LogY = N3.frac (-152434493227) (947077134549) := rfl
  have hInt2 : (947077134549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (947077134549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (896955098785544649433401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-152434493227 : Int) * (-152434493227 : Int) * (896955098785544649433401 : Int) = (23236274725372308873529 : Int) * 947077134549 * 947077134549 := rfl
  have hBridge6 : (q11EdgeS001G006082E0LogY * q11EdgeS001G006082E0LogY) = N3.frac (23236274725372308873529) (896955098785544649433401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G006082E0LogY ^ 2) = (q11EdgeS001G006082E0LogY * q11EdgeS001G006082E0LogY) := pow_two q11EdgeS001G006082E0LogY
  have hBridge8 : (q11EdgeS001G006082E0LogY ^ 2) = N3.frac (23236274725372308873529) (896955098785544649433401) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G006082E0LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G006082E0LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G006082E0LogH5_exact : hsum (q11EdgeS001G006082E0LogY ^ 2) 5 1 = q11EdgeS001G006082E0LogH5 := by
  have hBridge1 : q11EdgeS001G006082E0LogY = N3.frac (-152434493227) (947077134549) := rfl
  have hInt2 : (947077134549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (947077134549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (896955098785544649433401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-152434493227 : Int) * (-152434493227 : Int) * (896955098785544649433401 : Int) = (23236274725372308873529 : Int) * 947077134549 * 947077134549 := rfl
  have hBridge6 : (q11EdgeS001G006082E0LogY * q11EdgeS001G006082E0LogY) = N3.frac (23236274725372308873529) (896955098785544649433401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G006082E0LogY ^ 2) = (q11EdgeS001G006082E0LogY * q11EdgeS001G006082E0LogY) := pow_two q11EdgeS001G006082E0LogY
  have hBridge8 : (q11EdgeS001G006082E0LogY ^ 2) = N3.frac (23236274725372308873529) (896955098785544649433401) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G006082E0LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G006082E0LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (896955098785544649433401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (23236274725372308873529 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 896955098785544649433401 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G006082E0LogY ^ 2) * q11EdgeS001G006082E0LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G006082E0LogY ^ 2) * q11EdgeS001G006082E0LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G006082E0LogY ^ 2) * q11EdgeS001G006082E0LogH6)) = q11EdgeS001G006082E0LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G006082E0LogY ^ 2) 5 0 q11EdgeS001G006082E0LogH6 q11EdgeS001G006082E0LogH5 q11EdgeS001G006082E0LogH6_exact hBridge32
theorem q11EdgeS001G006082E0LogH4_exact : hsum (q11EdgeS001G006082E0LogY ^ 2) 4 2 = q11EdgeS001G006082E0LogH4 := by
  have hBridge1 : q11EdgeS001G006082E0LogY = N3.frac (-152434493227) (947077134549) := rfl
  have hInt2 : (947077134549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (947077134549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (896955098785544649433401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-152434493227 : Int) * (-152434493227 : Int) * (896955098785544649433401 : Int) = (23236274725372308873529 : Int) * 947077134549 * 947077134549 := rfl
  have hBridge6 : (q11EdgeS001G006082E0LogY * q11EdgeS001G006082E0LogY) = N3.frac (23236274725372308873529) (896955098785544649433401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G006082E0LogY ^ 2) = (q11EdgeS001G006082E0LogY * q11EdgeS001G006082E0LogY) := pow_two q11EdgeS001G006082E0LogY
  have hBridge8 : (q11EdgeS001G006082E0LogY ^ 2) = N3.frac (23236274725372308873529) (896955098785544649433401) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G006082E0LogH4 = N3.frac (124390525421843727452212) (1096278454071221238196379) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G006082E0LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (896955098785544649433401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (9866506086640991143767411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (23236274725372308873529 : Int) * (1 : Int) * (9866506086640991143767411 : Int) = (23236274725372308873529 : Int) * 896955098785544649433401 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G006082E0LogY ^ 2) * q11EdgeS001G006082E0LogH5) = N3.frac (23236274725372308873529) (9866506086640991143767411) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (9866506086640991143767411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1096278454071221238196379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 9866506086640991143767411 + (23236274725372308873529 : Int) * 9) * (1096278454071221238196379 : Int) = (124390525421843727452212 : Int) * 9 * 9866506086640991143767411 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G006082E0LogY ^ 2) * q11EdgeS001G006082E0LogH5)) = N3.frac (124390525421843727452212) (1096278454071221238196379) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1096278454071221238196379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1096278454071221238196379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (124390525421843727452212 : Int) * 1096278454071221238196379 = (124390525421843727452212 : Int) * 1096278454071221238196379 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G006082E0LogY ^ 2) * q11EdgeS001G006082E0LogH5)) = q11EdgeS001G006082E0LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G006082E0LogY ^ 2) 4 1 q11EdgeS001G006082E0LogH5 q11EdgeS001G006082E0LogH4 q11EdgeS001G006082E0LogH5_exact hBridge32
theorem q11EdgeS001G006082E0LogH3_exact : hsum (q11EdgeS001G006082E0LogY ^ 2) 3 3 = q11EdgeS001G006082E0LogH3 := by
  have hBridge1 : q11EdgeS001G006082E0LogY = N3.frac (-152434493227) (947077134549) := rfl
  have hInt2 : (947077134549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (947077134549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (896955098785544649433401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-152434493227 : Int) * (-152434493227 : Int) * (896955098785544649433401 : Int) = (23236274725372308873529 : Int) * 947077134549 * 947077134549 := rfl
  have hBridge6 : (q11EdgeS001G006082E0LogY * q11EdgeS001G006082E0LogY) = N3.frac (23236274725372308873529) (896955098785544649433401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G006082E0LogY ^ 2) = (q11EdgeS001G006082E0LogY * q11EdgeS001G006082E0LogY) := pow_two q11EdgeS001G006082E0LogY
  have hBridge8 : (q11EdgeS001G006082E0LogY ^ 2) = N3.frac (23236274725372308873529) (896955098785544649433401) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G006082E0LogH3 = N3.frac (143363593717352000287906931705694463325973561145) (983312549067916418570882756023383290481519854979) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G006082E0LogH4 = N3.frac (124390525421843727452212) (1096278454071221238196379) := rfl
  have hInt19 : (896955098785544649433401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1096278454071221238196379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (983312549067916418570882756023383290481519854979 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (23236274725372308873529 : Int) * (124390525421843727452212 : Int) * (983312549067916418570882756023383290481519854979 : Int) = (2890372421935369063495109416639707542899296148 : Int) * 896955098785544649433401 * 1096278454071221238196379 := rfl
  have hBridge23 : ((q11EdgeS001G006082E0LogY ^ 2) * q11EdgeS001G006082E0LogH4) = N3.frac (2890372421935369063495109416639707542899296148) (983312549067916418570882756023383290481519854979) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (983312549067916418570882756023383290481519854979 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (983312549067916418570882756023383290481519854979 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 983312549067916418570882756023383290481519854979 + (2890372421935369063495109416639707542899296148 : Int) * 7) * (983312549067916418570882756023383290481519854979 : Int) = (143363593717352000287906931705694463325973561145 : Int) * 7 * 983312549067916418570882756023383290481519854979 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G006082E0LogY ^ 2) * q11EdgeS001G006082E0LogH4)) = N3.frac (143363593717352000287906931705694463325973561145) (983312549067916418570882756023383290481519854979) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (983312549067916418570882756023383290481519854979 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (983312549067916418570882756023383290481519854979 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (143363593717352000287906931705694463325973561145 : Int) * 983312549067916418570882756023383290481519854979 = (143363593717352000287906931705694463325973561145 : Int) * 983312549067916418570882756023383290481519854979 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G006082E0LogY ^ 2) * q11EdgeS001G006082E0LogH4)) = q11EdgeS001G006082E0LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G006082E0LogY ^ 2) 3 2 q11EdgeS001G006082E0LogH4 q11EdgeS001G006082E0LogH3 q11EdgeS001G006082E0LogH4_exact hBridge32
theorem q11EdgeS001G006082E0LogH2_exact : hsum (q11EdgeS001G006082E0LogY ^ 2) 2 4 = q11EdgeS001G006082E0LogH2 := by
  have hBridge1 : q11EdgeS001G006082E0LogY = N3.frac (-152434493227) (947077134549) := rfl
  have hInt2 : (947077134549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (947077134549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (896955098785544649433401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-152434493227 : Int) * (-152434493227 : Int) * (896955098785544649433401 : Int) = (23236274725372308873529 : Int) * 947077134549 * 947077134549 := rfl
  have hBridge6 : (q11EdgeS001G006082E0LogY * q11EdgeS001G006082E0LogY) = N3.frac (23236274725372308873529) (896955098785544649433401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G006082E0LogY ^ 2) = (q11EdgeS001G006082E0LogY * q11EdgeS001G006082E0LogY) := pow_two q11EdgeS001G006082E0LogY
  have hBridge8 : (q11EdgeS001G006082E0LogY ^ 2) = N3.frac (23236274725372308873529) (896955098785544649433401) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G006082E0LogH2 = N3.frac (898643383832443944597575790167615544081886012443932384783001301805907104) (4409936022931393457580377423208245347654972643843478149429953220193767895) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G006082E0LogH3 = N3.frac (143363593717352000287906931705694463325973561145) (983312549067916418570882756023383290481519854979) := rfl
  have hInt19 : (896955098785544649433401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (983312549067916418570882756023383290481519854979 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (881987204586278691516075484641649069530994528768695629885990644038753579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (23236274725372308873529 : Int) * (143363593717352000287906931705694463325973561145 : Int) * (881987204586278691516075484641649069530994528768695629885990644038753579 : Int) = (3331235849233050616300061105193294910178296735047350979402131553430705 : Int) * 896955098785544649433401 * 983312549067916418570882756023383290481519854979 := rfl
  have hBridge23 : ((q11EdgeS001G006082E0LogY ^ 2) * q11EdgeS001G006082E0LogH3) = N3.frac (3331235849233050616300061105193294910178296735047350979402131553430705) (881987204586278691516075484641649069530994528768695629885990644038753579) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (881987204586278691516075484641649069530994528768695629885990644038753579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (4409936022931393457580377423208245347654972643843478149429953220193767895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 881987204586278691516075484641649069530994528768695629885990644038753579 + (3331235849233050616300061105193294910178296735047350979402131553430705 : Int) * 5) * (4409936022931393457580377423208245347654972643843478149429953220193767895 : Int) = (898643383832443944597575790167615544081886012443932384783001301805907104 : Int) * 5 * 881987204586278691516075484641649069530994528768695629885990644038753579 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G006082E0LogY ^ 2) * q11EdgeS001G006082E0LogH3)) = N3.frac (898643383832443944597575790167615544081886012443932384783001301805907104) (4409936022931393457580377423208245347654972643843478149429953220193767895) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (4409936022931393457580377423208245347654972643843478149429953220193767895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4409936022931393457580377423208245347654972643843478149429953220193767895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (898643383832443944597575790167615544081886012443932384783001301805907104 : Int) * 4409936022931393457580377423208245347654972643843478149429953220193767895 = (898643383832443944597575790167615544081886012443932384783001301805907104 : Int) * 4409936022931393457580377423208245347654972643843478149429953220193767895 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G006082E0LogY ^ 2) * q11EdgeS001G006082E0LogH3)) = q11EdgeS001G006082E0LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G006082E0LogY ^ 2) 2 3 q11EdgeS001G006082E0LogH3 q11EdgeS001G006082E0LogH2 q11EdgeS001G006082E0LogH3_exact hBridge32
theorem q11EdgeS001G006082E0LogH1_exact : hsum (q11EdgeS001G006082E0LogY ^ 2) 1 5 = q11EdgeS001G006082E0LogH1 := by
  have hBridge1 : q11EdgeS001G006082E0LogY = N3.frac (-152434493227) (947077134549) := rfl
  have hInt2 : (947077134549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (947077134549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (896955098785544649433401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-152434493227 : Int) * (-152434493227 : Int) * (896955098785544649433401 : Int) = (23236274725372308873529 : Int) * 947077134549 * 947077134549 := rfl
  have hBridge6 : (q11EdgeS001G006082E0LogY * q11EdgeS001G006082E0LogY) = N3.frac (23236274725372308873529) (896955098785544649433401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G006082E0LogY ^ 2) = (q11EdgeS001G006082E0LogY * q11EdgeS001G006082E0LogY) := pow_two q11EdgeS001G006082E0LogY
  have hBridge8 : (q11EdgeS001G006082E0LogY ^ 2) = N3.frac (23236274725372308873529) (896955098785544649433401) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G006082E0LogH1 = N3.frac (1339385991575655501496749023772273832082911477989038805880783072368526326936690570444102610136981) (3955514601086359913177934381501102008324348759071331240714442187401846087133602978650443054460895) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G006082E0LogH2 = N3.frac (898643383832443944597575790167615544081886012443932384783001301805907104) (4409936022931393457580377423208245347654972643843478149429953220193767895) := rfl
  have hInt19 : (896955098785544649433401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4409936022931393457580377423208245347654972643843478149429953220193767895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3955514601086359913177934381501102008324348759071331240714442187401846087133602978650443054460895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (23236274725372308873529 : Int) * (898643383832443944597575790167615544081886012443932384783001301805907104 : Int) * (3955514601086359913177934381501102008324348759071331240714442187401846087133602978650443054460895 : Int) = (20881124546868863770770896605239829308128558298595058975969009901244297892156244227288258650016 : Int) * 896955098785544649433401 * 4409936022931393457580377423208245347654972643843478149429953220193767895 := rfl
  have hBridge23 : ((q11EdgeS001G006082E0LogY ^ 2) * q11EdgeS001G006082E0LogH2) = N3.frac (20881124546868863770770896605239829308128558298595058975969009901244297892156244227288258650016) (3955514601086359913177934381501102008324348759071331240714442187401846087133602978650443054460895) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3955514601086359913177934381501102008324348759071331240714442187401846087133602978650443054460895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (3955514601086359913177934381501102008324348759071331240714442187401846087133602978650443054460895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3955514601086359913177934381501102008324348759071331240714442187401846087133602978650443054460895 + (20881124546868863770770896605239829308128558298595058975969009901244297892156244227288258650016 : Int) * 3) * (3955514601086359913177934381501102008324348759071331240714442187401846087133602978650443054460895 : Int) = (1339385991575655501496749023772273832082911477989038805880783072368526326936690570444102610136981 : Int) * 3 * 3955514601086359913177934381501102008324348759071331240714442187401846087133602978650443054460895 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G006082E0LogY ^ 2) * q11EdgeS001G006082E0LogH2)) = N3.frac (1339385991575655501496749023772273832082911477989038805880783072368526326936690570444102610136981) (3955514601086359913177934381501102008324348759071331240714442187401846087133602978650443054460895) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (3955514601086359913177934381501102008324348759071331240714442187401846087133602978650443054460895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3955514601086359913177934381501102008324348759071331240714442187401846087133602978650443054460895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1339385991575655501496749023772273832082911477989038805880783072368526326936690570444102610136981 : Int) * 3955514601086359913177934381501102008324348759071331240714442187401846087133602978650443054460895 = (1339385991575655501496749023772273832082911477989038805880783072368526326936690570444102610136981 : Int) * 3955514601086359913177934381501102008324348759071331240714442187401846087133602978650443054460895 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G006082E0LogY ^ 2) * q11EdgeS001G006082E0LogH2)) = q11EdgeS001G006082E0LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G006082E0LogY ^ 2) 1 4 q11EdgeS001G006082E0LogH2 q11EdgeS001G006082E0LogH1 q11EdgeS001G006082E0LogH2_exact hBridge32
theorem q11EdgeS001G006082E0LogH0_exact : hsum (q11EdgeS001G006082E0LogY ^ 2) 0 6 = q11EdgeS001G006082E0LogH0 := by
  have hBridge1 : q11EdgeS001G006082E0LogY = N3.frac (-152434493227) (947077134549) := rfl
  have hInt2 : (947077134549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (947077134549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (896955098785544649433401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-152434493227 : Int) * (-152434493227 : Int) * (896955098785544649433401 : Int) = (23236274725372308873529 : Int) * 947077134549 * 947077134549 := rfl
  have hBridge6 : (q11EdgeS001G006082E0LogY * q11EdgeS001G006082E0LogY) = N3.frac (23236274725372308873529) (896955098785544649433401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G006082E0LogY ^ 2) = (q11EdgeS001G006082E0LogY * q11EdgeS001G006082E0LogY) := pow_two q11EdgeS001G006082E0LogY
  have hBridge8 : (q11EdgeS001G006082E0LogY ^ 2) = N3.frac (23236274725372308873529) (896955098785544649433401) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G006082E0LogH0 = N3.frac (3579041330628647325171349388901640886779811601891363846717772168780103826678530811239928834377312600015908930299756229844) (3547918989765080193026869224907350749977108266098309037613539624196392250856092763740037121636498859353762317247261353895) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G006082E0LogH1 = N3.frac (1339385991575655501496749023772273832082911477989038805880783072368526326936690570444102610136981) (3955514601086359913177934381501102008324348759071331240714442187401846087133602978650443054460895) := rfl
  have hInt19 : (896955098785544649433401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3955514601086359913177934381501102008324348759071331240714442187401846087133602978650443054460895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3547918989765080193026869224907350749977108266098309037613539624196392250856092763740037121636498859353762317247261353895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (23236274725372308873529 : Int) * (1339385991575655501496749023772273832082911477989038805880783072368526326936690570444102610136981 : Int) * (3547918989765080193026869224907350749977108266098309037613539624196392250856092763740037121636498859353762317247261353895 : Int) = (31122340863567132144480163994290136802703335793054809104232544583711575822438047499891712740813740662146613052494875949 : Int) * 896955098785544649433401 * 3955514601086359913177934381501102008324348759071331240714442187401846087133602978650443054460895 := rfl
  have hBridge23 : ((q11EdgeS001G006082E0LogY ^ 2) * q11EdgeS001G006082E0LogH1) = N3.frac (31122340863567132144480163994290136802703335793054809104232544583711575822438047499891712740813740662146613052494875949) (3547918989765080193026869224907350749977108266098309037613539624196392250856092763740037121636498859353762317247261353895) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3547918989765080193026869224907350749977108266098309037613539624196392250856092763740037121636498859353762317247261353895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (3547918989765080193026869224907350749977108266098309037613539624196392250856092763740037121636498859353762317247261353895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3547918989765080193026869224907350749977108266098309037613539624196392250856092763740037121636498859353762317247261353895 + (31122340863567132144480163994290136802703335793054809104232544583711575822438047499891712740813740662146613052494875949 : Int) * 1) * (3547918989765080193026869224907350749977108266098309037613539624196392250856092763740037121636498859353762317247261353895 : Int) = (3579041330628647325171349388901640886779811601891363846717772168780103826678530811239928834377312600015908930299756229844 : Int) * 1 * 3547918989765080193026869224907350749977108266098309037613539624196392250856092763740037121636498859353762317247261353895 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G006082E0LogY ^ 2) * q11EdgeS001G006082E0LogH1)) = N3.frac (3579041330628647325171349388901640886779811601891363846717772168780103826678530811239928834377312600015908930299756229844) (3547918989765080193026869224907350749977108266098309037613539624196392250856092763740037121636498859353762317247261353895) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (3547918989765080193026869224907350749977108266098309037613539624196392250856092763740037121636498859353762317247261353895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3547918989765080193026869224907350749977108266098309037613539624196392250856092763740037121636498859353762317247261353895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3579041330628647325171349388901640886779811601891363846717772168780103826678530811239928834377312600015908930299756229844 : Int) * 3547918989765080193026869224907350749977108266098309037613539624196392250856092763740037121636498859353762317247261353895 = (3579041330628647325171349388901640886779811601891363846717772168780103826678530811239928834377312600015908930299756229844 : Int) * 3547918989765080193026869224907350749977108266098309037613539624196392250856092763740037121636498859353762317247261353895 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G006082E0LogY ^ 2) * q11EdgeS001G006082E0LogH1)) = q11EdgeS001G006082E0LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G006082E0LogY ^ 2) 0 5 q11EdgeS001G006082E0LogH1 q11EdgeS001G006082E0LogH0 q11EdgeS001G006082E0LogH1_exact hBridge32
theorem q11EdgeS001G006082E0LogP0_exact : (q11EdgeS001G006082E0LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G006082E0LogP0 := by
  have hBridge1 : q11EdgeS001G006082E0LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G006082E0LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G006082E0LogP1_exact : (q11EdgeS001G006082E0LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G006082E0LogP1 := by
  have hBridge1 : q11EdgeS001G006082E0LogP1 = N3.frac (23236274725372308873529) (896955098785544649433401) := rfl
  have hBridge2 : q11EdgeS001G006082E0LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G006082E0LogY = N3.frac (-152434493227) (947077134549) := rfl
  have hInt4 : (947077134549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (947077134549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (896955098785544649433401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-152434493227 : Int) * (-152434493227 : Int) * (896955098785544649433401 : Int) = (23236274725372308873529 : Int) * 947077134549 * 947077134549 := rfl
  have hBridge8 : (q11EdgeS001G006082E0LogY * q11EdgeS001G006082E0LogY) = N3.frac (23236274725372308873529) (896955098785544649433401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G006082E0LogY ^ 2) = (q11EdgeS001G006082E0LogY * q11EdgeS001G006082E0LogY) := pow_two q11EdgeS001G006082E0LogY
  have hBridge10 : (q11EdgeS001G006082E0LogY ^ 2) = N3.frac (23236274725372308873529) (896955098785544649433401) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (896955098785544649433401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (896955098785544649433401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (23236274725372308873529 : Int) * (896955098785544649433401 : Int) = (23236274725372308873529 : Int) * 1 * 896955098785544649433401 := rfl
  have hBridge15 : (q11EdgeS001G006082E0LogP0 * (q11EdgeS001G006082E0LogY ^ 2)) = N3.frac (23236274725372308873529) (896955098785544649433401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (896955098785544649433401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (896955098785544649433401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (23236274725372308873529 : Int) * 896955098785544649433401 = (23236274725372308873529 : Int) * 896955098785544649433401 := rfl
  have hBridge19 : (q11EdgeS001G006082E0LogP0 * (q11EdgeS001G006082E0LogY ^ 2)) = q11EdgeS001G006082E0LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G006082E0LogY ^ 2) 0 q11EdgeS001G006082E0LogP0 q11EdgeS001G006082E0LogP1 q11EdgeS001G006082E0LogP0_exact hBridge19
theorem q11EdgeS001G006082E0LogP2_exact : (q11EdgeS001G006082E0LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G006082E0LogP2 := by
  have hBridge1 : q11EdgeS001G006082E0LogP2 = N3.frac (539924463112975968160888862406358432916913841) (804528449237386160648904073110040874030334426801) := rfl
  have hBridge2 : q11EdgeS001G006082E0LogP1 = N3.frac (23236274725372308873529) (896955098785544649433401) := rfl
  have hBridge3 : q11EdgeS001G006082E0LogY = N3.frac (-152434493227) (947077134549) := rfl
  have hInt4 : (947077134549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (947077134549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (896955098785544649433401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-152434493227 : Int) * (-152434493227 : Int) * (896955098785544649433401 : Int) = (23236274725372308873529 : Int) * 947077134549 * 947077134549 := rfl
  have hBridge8 : (q11EdgeS001G006082E0LogY * q11EdgeS001G006082E0LogY) = N3.frac (23236274725372308873529) (896955098785544649433401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G006082E0LogY ^ 2) = (q11EdgeS001G006082E0LogY * q11EdgeS001G006082E0LogY) := pow_two q11EdgeS001G006082E0LogY
  have hBridge10 : (q11EdgeS001G006082E0LogY ^ 2) = N3.frac (23236274725372308873529) (896955098785544649433401) := hBridge9.trans hBridge8
  have hInt11 : (896955098785544649433401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (896955098785544649433401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (804528449237386160648904073110040874030334426801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (23236274725372308873529 : Int) * (23236274725372308873529 : Int) * (804528449237386160648904073110040874030334426801 : Int) = (539924463112975968160888862406358432916913841 : Int) * 896955098785544649433401 * 896955098785544649433401 := rfl
  have hBridge15 : (q11EdgeS001G006082E0LogP1 * (q11EdgeS001G006082E0LogY ^ 2)) = N3.frac (539924463112975968160888862406358432916913841) (804528449237386160648904073110040874030334426801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (804528449237386160648904073110040874030334426801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (804528449237386160648904073110040874030334426801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (539924463112975968160888862406358432916913841 : Int) * 804528449237386160648904073110040874030334426801 = (539924463112975968160888862406358432916913841 : Int) * 804528449237386160648904073110040874030334426801 := rfl
  have hBridge19 : (q11EdgeS001G006082E0LogP1 * (q11EdgeS001G006082E0LogY ^ 2)) = q11EdgeS001G006082E0LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G006082E0LogY ^ 2) 1 q11EdgeS001G006082E0LogP1 q11EdgeS001G006082E0LogP2 q11EdgeS001G006082E0LogP1_exact hBridge19
theorem q11EdgeS001G006082E0LogP3_exact : (q11EdgeS001G006082E0LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G006082E0LogP3 := by
  have hBridge1 : q11EdgeS001G006082E0LogP3 = N3.frac (12545833155842256977161608802435697836275766693037274630793858614889) (721625894661500747604061760161349238707177341719841878997628708758980201) := rfl
  have hBridge2 : q11EdgeS001G006082E0LogP2 = N3.frac (539924463112975968160888862406358432916913841) (804528449237386160648904073110040874030334426801) := rfl
  have hBridge3 : q11EdgeS001G006082E0LogY = N3.frac (-152434493227) (947077134549) := rfl
  have hInt4 : (947077134549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (947077134549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (896955098785544649433401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-152434493227 : Int) * (-152434493227 : Int) * (896955098785544649433401 : Int) = (23236274725372308873529 : Int) * 947077134549 * 947077134549 := rfl
  have hBridge8 : (q11EdgeS001G006082E0LogY * q11EdgeS001G006082E0LogY) = N3.frac (23236274725372308873529) (896955098785544649433401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G006082E0LogY ^ 2) = (q11EdgeS001G006082E0LogY * q11EdgeS001G006082E0LogY) := pow_two q11EdgeS001G006082E0LogY
  have hBridge10 : (q11EdgeS001G006082E0LogY ^ 2) = N3.frac (23236274725372308873529) (896955098785544649433401) := hBridge9.trans hBridge8
  have hInt11 : (804528449237386160648904073110040874030334426801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (896955098785544649433401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (721625894661500747604061760161349238707177341719841878997628708758980201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (539924463112975968160888862406358432916913841 : Int) * (23236274725372308873529 : Int) * (721625894661500747604061760161349238707177341719841878997628708758980201 : Int) = (12545833155842256977161608802435697836275766693037274630793858614889 : Int) * 804528449237386160648904073110040874030334426801 * 896955098785544649433401 := rfl
  have hBridge15 : (q11EdgeS001G006082E0LogP2 * (q11EdgeS001G006082E0LogY ^ 2)) = N3.frac (12545833155842256977161608802435697836275766693037274630793858614889) (721625894661500747604061760161349238707177341719841878997628708758980201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (721625894661500747604061760161349238707177341719841878997628708758980201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (721625894661500747604061760161349238707177341719841878997628708758980201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (12545833155842256977161608802435697836275766693037274630793858614889 : Int) * 721625894661500747604061760161349238707177341719841878997628708758980201 = (12545833155842256977161608802435697836275766693037274630793858614889 : Int) * 721625894661500747604061760161349238707177341719841878997628708758980201 := rfl
  have hBridge19 : (q11EdgeS001G006082E0LogP2 * (q11EdgeS001G006082E0LogY ^ 2)) = q11EdgeS001G006082E0LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G006082E0LogY ^ 2) 2 q11EdgeS001G006082E0LogP2 q11EdgeS001G006082E0LogP3 q11EdgeS001G006082E0LogP2_exact hBridge19
theorem q11EdgeS001G006082E0LogP4_exact : (q11EdgeS001G006082E0LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G006082E0LogP4 := by
  have hBridge1 : q11EdgeS001G006082E0LogP4 = N3.frac (291518425867835346895109602656758103323811991112299711356484568863767850256445615817373281) (647266025632313440338207444245634874089438887848036021207817812483938450621862305597345227093601) := rfl
  have hBridge2 : q11EdgeS001G006082E0LogP3 = N3.frac (12545833155842256977161608802435697836275766693037274630793858614889) (721625894661500747604061760161349238707177341719841878997628708758980201) := rfl
  have hBridge3 : q11EdgeS001G006082E0LogY = N3.frac (-152434493227) (947077134549) := rfl
  have hInt4 : (947077134549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (947077134549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (896955098785544649433401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-152434493227 : Int) * (-152434493227 : Int) * (896955098785544649433401 : Int) = (23236274725372308873529 : Int) * 947077134549 * 947077134549 := rfl
  have hBridge8 : (q11EdgeS001G006082E0LogY * q11EdgeS001G006082E0LogY) = N3.frac (23236274725372308873529) (896955098785544649433401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G006082E0LogY ^ 2) = (q11EdgeS001G006082E0LogY * q11EdgeS001G006082E0LogY) := pow_two q11EdgeS001G006082E0LogY
  have hBridge10 : (q11EdgeS001G006082E0LogY ^ 2) = N3.frac (23236274725372308873529) (896955098785544649433401) := hBridge9.trans hBridge8
  have hInt11 : (721625894661500747604061760161349238707177341719841878997628708758980201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (896955098785544649433401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (647266025632313440338207444245634874089438887848036021207817812483938450621862305597345227093601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (12545833155842256977161608802435697836275766693037274630793858614889 : Int) * (23236274725372308873529 : Int) * (647266025632313440338207444245634874089438887848036021207817812483938450621862305597345227093601 : Int) = (291518425867835346895109602656758103323811991112299711356484568863767850256445615817373281 : Int) * 721625894661500747604061760161349238707177341719841878997628708758980201 * 896955098785544649433401 := rfl
  have hBridge15 : (q11EdgeS001G006082E0LogP3 * (q11EdgeS001G006082E0LogY ^ 2)) = N3.frac (291518425867835346895109602656758103323811991112299711356484568863767850256445615817373281) (647266025632313440338207444245634874089438887848036021207817812483938450621862305597345227093601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (647266025632313440338207444245634874089438887848036021207817812483938450621862305597345227093601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (647266025632313440338207444245634874089438887848036021207817812483938450621862305597345227093601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (291518425867835346895109602656758103323811991112299711356484568863767850256445615817373281 : Int) * 647266025632313440338207444245634874089438887848036021207817812483938450621862305597345227093601 = (291518425867835346895109602656758103323811991112299711356484568863767850256445615817373281 : Int) * 647266025632313440338207444245634874089438887848036021207817812483938450621862305597345227093601 := rfl
  have hBridge19 : (q11EdgeS001G006082E0LogP3 * (q11EdgeS001G006082E0LogY ^ 2)) = q11EdgeS001G006082E0LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G006082E0LogY ^ 2) 3 q11EdgeS001G006082E0LogP3 q11EdgeS001G006082E0LogP4 q11EdgeS001G006082E0LogP3_exact hBridge19
theorem q11EdgeS001G006082E0LogP5_exact : (q11EdgeS001G006082E0LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G006082E0LogP5 := by
  have hBridge1 : q11EdgeS001G006082E0LogP5 = N3.frac (6773802230973103558268243558554188370586159454822185452750680717613455485564572666945834206187039675836812778649) (580568561961558577040760418621202849996254079906996024336761029413955095594633361339278801722336176985161106458642767001) := rfl
  have hBridge2 : q11EdgeS001G006082E0LogP4 = N3.frac (291518425867835346895109602656758103323811991112299711356484568863767850256445615817373281) (647266025632313440338207444245634874089438887848036021207817812483938450621862305597345227093601) := rfl
  have hBridge3 : q11EdgeS001G006082E0LogY = N3.frac (-152434493227) (947077134549) := rfl
  have hInt4 : (947077134549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (947077134549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (896955098785544649433401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-152434493227 : Int) * (-152434493227 : Int) * (896955098785544649433401 : Int) = (23236274725372308873529 : Int) * 947077134549 * 947077134549 := rfl
  have hBridge8 : (q11EdgeS001G006082E0LogY * q11EdgeS001G006082E0LogY) = N3.frac (23236274725372308873529) (896955098785544649433401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G006082E0LogY ^ 2) = (q11EdgeS001G006082E0LogY * q11EdgeS001G006082E0LogY) := pow_two q11EdgeS001G006082E0LogY
  have hBridge10 : (q11EdgeS001G006082E0LogY ^ 2) = N3.frac (23236274725372308873529) (896955098785544649433401) := hBridge9.trans hBridge8
  have hInt11 : (647266025632313440338207444245634874089438887848036021207817812483938450621862305597345227093601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (896955098785544649433401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (580568561961558577040760418621202849996254079906996024336761029413955095594633361339278801722336176985161106458642767001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (291518425867835346895109602656758103323811991112299711356484568863767850256445615817373281 : Int) * (23236274725372308873529 : Int) * (580568561961558577040760418621202849996254079906996024336761029413955095594633361339278801722336176985161106458642767001 : Int) = (6773802230973103558268243558554188370586159454822185452750680717613455485564572666945834206187039675836812778649 : Int) * 647266025632313440338207444245634874089438887848036021207817812483938450621862305597345227093601 * 896955098785544649433401 := rfl
  have hBridge15 : (q11EdgeS001G006082E0LogP4 * (q11EdgeS001G006082E0LogY ^ 2)) = N3.frac (6773802230973103558268243558554188370586159454822185452750680717613455485564572666945834206187039675836812778649) (580568561961558577040760418621202849996254079906996024336761029413955095594633361339278801722336176985161106458642767001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (580568561961558577040760418621202849996254079906996024336761029413955095594633361339278801722336176985161106458642767001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (580568561961558577040760418621202849996254079906996024336761029413955095594633361339278801722336176985161106458642767001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (6773802230973103558268243558554188370586159454822185452750680717613455485564572666945834206187039675836812778649 : Int) * 580568561961558577040760418621202849996254079906996024336761029413955095594633361339278801722336176985161106458642767001 = (6773802230973103558268243558554188370586159454822185452750680717613455485564572666945834206187039675836812778649 : Int) * 580568561961558577040760418621202849996254079906996024336761029413955095594633361339278801722336176985161106458642767001 := rfl
  have hBridge19 : (q11EdgeS001G006082E0LogP4 * (q11EdgeS001G006082E0LogY ^ 2)) = q11EdgeS001G006082E0LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G006082E0LogY ^ 2) 4 q11EdgeS001G006082E0LogP4 q11EdgeS001G006082E0LogP5 q11EdgeS001G006082E0LogP4_exact hBridge19
theorem q11EdgeS001G006082E0LogP6_exact : (q11EdgeS001G006082E0LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G006082E0LogP6 := by
  have hBridge1 : q11EdgeS001G006082E0LogP6 = N3.frac (157397929574230885043917775829052656151638830599062332229076544718137934811599289177463062079485215468383818657068811432573481612482321) (520743931846011373180482090496027077783197840824834448801175533208363359928124333073827491350944244066588464344472837045425095218471561510000401) := rfl
  have hBridge2 : q11EdgeS001G006082E0LogP5 = N3.frac (6773802230973103558268243558554188370586159454822185452750680717613455485564572666945834206187039675836812778649) (580568561961558577040760418621202849996254079906996024336761029413955095594633361339278801722336176985161106458642767001) := rfl
  have hBridge3 : q11EdgeS001G006082E0LogY = N3.frac (-152434493227) (947077134549) := rfl
  have hInt4 : (947077134549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (947077134549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (896955098785544649433401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-152434493227 : Int) * (-152434493227 : Int) * (896955098785544649433401 : Int) = (23236274725372308873529 : Int) * 947077134549 * 947077134549 := rfl
  have hBridge8 : (q11EdgeS001G006082E0LogY * q11EdgeS001G006082E0LogY) = N3.frac (23236274725372308873529) (896955098785544649433401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G006082E0LogY ^ 2) = (q11EdgeS001G006082E0LogY * q11EdgeS001G006082E0LogY) := pow_two q11EdgeS001G006082E0LogY
  have hBridge10 : (q11EdgeS001G006082E0LogY ^ 2) = N3.frac (23236274725372308873529) (896955098785544649433401) := hBridge9.trans hBridge8
  have hInt11 : (580568561961558577040760418621202849996254079906996024336761029413955095594633361339278801722336176985161106458642767001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (896955098785544649433401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (520743931846011373180482090496027077783197840824834448801175533208363359928124333073827491350944244066588464344472837045425095218471561510000401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (6773802230973103558268243558554188370586159454822185452750680717613455485564572666945834206187039675836812778649 : Int) * (23236274725372308873529 : Int) * (520743931846011373180482090496027077783197840824834448801175533208363359928124333073827491350944244066588464344472837045425095218471561510000401 : Int) = (157397929574230885043917775829052656151638830599062332229076544718137934811599289177463062079485215468383818657068811432573481612482321 : Int) * 580568561961558577040760418621202849996254079906996024336761029413955095594633361339278801722336176985161106458642767001 * 896955098785544649433401 := rfl
  have hBridge15 : (q11EdgeS001G006082E0LogP5 * (q11EdgeS001G006082E0LogY ^ 2)) = N3.frac (157397929574230885043917775829052656151638830599062332229076544718137934811599289177463062079485215468383818657068811432573481612482321) (520743931846011373180482090496027077783197840824834448801175533208363359928124333073827491350944244066588464344472837045425095218471561510000401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (520743931846011373180482090496027077783197840824834448801175533208363359928124333073827491350944244066588464344472837045425095218471561510000401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (520743931846011373180482090496027077783197840824834448801175533208363359928124333073827491350944244066588464344472837045425095218471561510000401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (157397929574230885043917775829052656151638830599062332229076544718137934811599289177463062079485215468383818657068811432573481612482321 : Int) * 520743931846011373180482090496027077783197840824834448801175533208363359928124333073827491350944244066588464344472837045425095218471561510000401 = (157397929574230885043917775829052656151638830599062332229076544718137934811599289177463062079485215468383818657068811432573481612482321 : Int) * 520743931846011373180482090496027077783197840824834448801175533208363359928124333073827491350944244066588464344472837045425095218471561510000401 := rfl
  have hBridge19 : (q11EdgeS001G006082E0LogP5 * (q11EdgeS001G006082E0LogY ^ 2)) = q11EdgeS001G006082E0LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G006082E0LogY ^ 2) 5 q11EdgeS001G006082E0LogP5 q11EdgeS001G006082E0LogP6 q11EdgeS001G006082E0LogP5_exact hBridge19
def q11EdgeS001G006082E0LogPositive : QI := ⟨((1929326975231 : Rat) / 1099511627776), ((1929326975453 : Rat) / 1099511627776)⟩
theorem q11EdgeS001G006082E0LogPositive_exact : logPos q11EdgeS001G006082E0LogArgument q11EdgeS001G006082E0LogK = q11EdgeS001G006082E0LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G006082E0LogArgument q11EdgeS001G006082E0LogK q11EdgeS001G006082E0LogDown q11EdgeS001G006082E0LogUp q11EdgeS001G006082E0LogY q11EdgeS001G006082E0LogH0 q11EdgeS001G006082E0LogP6 q11EdgeS001G006082E0LogPositive
    q11EdgeS001G006082E0LogDown_exact q11EdgeS001G006082E0LogUp_exact q11EdgeS001G006082E0LogY_exact q11EdgeS001G006082E0LogH0_exact q11EdgeS001G006082E0LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G006082E0LogDown = N3.frac (397321320661) (549755813888) := rfl
  have hBridge5 : q11EdgeS001G006082E0LogUp = N3.frac (794642641323) (1099511627776) := rfl
  have hBridge6 : q11EdgeS001G006082E0LogY = N3.frac (-152434493227) (947077134549) := rfl
  have hBridge7 : q11EdgeS001G006082E0LogH0 = N3.frac (3579041330628647325171349388901640886779811601891363846717772168780103826678530811239928834377312600015908930299756229844) (3547918989765080193026869224907350749977108266098309037613539624196392250856092763740037121636498859353762317247261353895) := rfl
  have hBridge8 : q11EdgeS001G006082E0LogP6 = N3.frac (157397929574230885043917775829052656151638830599062332229076544718137934811599289177463062079485215468383818657068811432573481612482321) (520743931846011373180482090496027077783197840824834448801175533208363359928124333073827491350944244066588464344472837045425095218471561510000401) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (397321320661 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 397321320660 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G006082E0LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (947077134549 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 947077134548 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-152434493227 : Int) * 1 < (0 : Int) * 947077134549 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 152434493226 rfl
  have hBridge16 : q11EdgeS001G006082E0LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS001G006082E0LogY) = N3.frac (152434493227) (947077134549) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-152434493227) (947077134549))
  have hInt18 : (947077134549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (3547918989765080193026869224907350749977108266098309037613539624196392250856092763740037121636498859353762317247261353895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3360152950438695007873083116489806368295205824001528323677300968529189479764416726841048405506385109289468181320950564564582820218355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-152434493227 : Int) * (3579041330628647325171349388901640886779811601891363846717772168780103826678530811239928834377312600015908930299756229844 : Int) * (3360152950438695007873083116489806368295205824001528323677300968529189479764416726841048405506385109289468181320950564564582820218355 : Int) = (-545569351472865608341003725036977766725023465468845122682292907842439837620185286852263747375850462289586829928027006097906273266588 : Int) * 947077134549 * 3547918989765080193026869224907350749977108266098309037613539624196392250856092763740037121636498859353762317247261353895 := rfl
  have hBridge22 : (q11EdgeS001G006082E0LogY * q11EdgeS001G006082E0LogH0) = N3.frac (-545569351472865608341003725036977766725023465468845122682292907842439837620185286852263747375850462289586829928027006097906273266588) (3360152950438695007873083116489806368295205824001528323677300968529189479764416726841048405506385109289468181320950564564582820218355) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (3360152950438695007873083116489806368295205824001528323677300968529189479764416726841048405506385109289468181320950564564582820218355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3360152950438695007873083116489806368295205824001528323677300968529189479764416726841048405506385109289468181320950564564582820218355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-545569351472865608341003725036977766725023465468845122682292907842439837620185286852263747375850462289586829928027006097906273266588 : Int) * (3360152950438695007873083116489806368295205824001528323677300968529189479764416726841048405506385109289468181320950564564582820218355 : Int) = (-1091138702945731216682007450073955533450046930937690245364585815684879675240370573704527494751700924579173659856054012195812546533176 : Int) * 1 * 3360152950438695007873083116489806368295205824001528323677300968529189479764416726841048405506385109289468181320950564564582820218355 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS001G006082E0LogY * q11EdgeS001G006082E0LogH0)) = N3.frac (-1091138702945731216682007450073955533450046930937690245364585815684879675240370573704527494751700924579173659856054012195812546533176) (3360152950438695007873083116489806368295205824001528323677300968529189479764416726841048405506385109289468181320950564564582820218355) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (947077134549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (520743931846011373180482090496027077783197840824834448801175533208363359928124333073827491350944244066588464344472837045425095218471561510000401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (493184670806500199226635686881390630895624950146348020407921172213743963482729923963762209776593355616049497961381590174945814529125527610336779386920954149 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (152434493227 : Int) * (157397929574230885043917775829052656151638830599062332229076544718137934811599289177463062079485215468383818657068811432573481612482321 : Int) * (493184670806500199226635686881390630895624950146348020407921172213743963482729923963762209776593355616049497961381590174945814529125527610336779386920954149 : Int) = (23992873629626920839961299797158631423973349207902967434723992368301559648090499367160007537597969612961988837717351971991562550037745399131739867 : Int) * 947077134549 * 520743931846011373180482090496027077783197840824834448801175533208363359928124333073827491350944244066588464344472837045425095218471561510000401 := rfl
  have hBridge32 : ((-q11EdgeS001G006082E0LogY) * q11EdgeS001G006082E0LogP6) = N3.frac (23992873629626920839961299797158631423973349207902967434723992368301559648090499367160007537597969612961988837717351971991562550037745399131739867) (493184670806500199226635686881390630895624950146348020407921172213743963482729923963762209776593355616049497961381590174945814529125527610336779386920954149) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (947077134549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (947077134549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (896955098785544649433401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-152434493227 : Int) * (-152434493227 : Int) * (896955098785544649433401 : Int) = (23236274725372308873529 : Int) * 947077134549 * 947077134549 := rfl
  have hBridge37 : (q11EdgeS001G006082E0LogY * q11EdgeS001G006082E0LogY) = N3.frac (23236274725372308873529) (896955098785544649433401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS001G006082E0LogY ^ 2) = (q11EdgeS001G006082E0LogY * q11EdgeS001G006082E0LogY) := pow_two q11EdgeS001G006082E0LogY
  have hBridge39 : (q11EdgeS001G006082E0LogY ^ 2) = N3.frac (23236274725372308873529) (896955098785544649433401) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (896955098785544649433401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (896955098785544649433401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 896955098785544649433401 - (23236274725372308873529 : Int) * 1) * (896955098785544649433401 : Int) = (873718824060172340559872 : Int) * 1 * 896955098785544649433401 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS001G006082E0LogY ^ 2)) = N3.frac (873718824060172340559872) (896955098785544649433401) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (493184670806500199226635686881390630895624950146348020407921172213743963482729923963762209776593355616049497961381590174945814529125527610336779386920954149 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (896955098785544649433401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (480408362921391570661188563939746393147014732541173521030399403647679607373584939108582694736536312915243750971189130547366936519023970171506156294507593728 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (873718824060172340559872 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (23992873629626920839961299797158631423973349207902967434723992368301559648090499367160007537597969612961988837717351971991562550037745399131739867 : Int) * 896955098785544649433401 * (480408362921391570661188563939746393147014732541173521030399403647679607373584939108582694736536312915243750971189130547366936519023970171506156294507593728 : Int) = (23992873629626920839961299797158631423973349207902967434723992368301559648090499367160007537597969612961988837717351971991562550037745399131739867 : Int) * 493184670806500199226635686881390630895624950146348020407921172213743963482729923963762209776593355616049497961381590174945814529125527610336779386920954149 * (873718824060172340559872 : Int) := rfl
  have hBridge50 : (((-q11EdgeS001G006082E0LogY) * q11EdgeS001G006082E0LogP6) / ((1 : Rat) - (q11EdgeS001G006082E0LogY ^ 2))) = N3.frac (23992873629626920839961299797158631423973349207902967434723992368301559648090499367160007537597969612961988837717351971991562550037745399131739867) (480408362921391570661188563939746393147014732541173521030399403647679607373584939108582694736536312915243750971189130547366936519023970171506156294507593728) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (480408362921391570661188563939746393147014732541173521030399403647679607373584939108582694736536312915243750971189130547366936519023970171506156294507593728 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (240204181460695785330594281969873196573507366270586760515199701823839803686792469554291347368268156457621875485594565273683468259511985085753078147253796864 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (23992873629626920839961299797158631423973349207902967434723992368301559648090499367160007537597969612961988837717351971991562550037745399131739867 : Int) * (240204181460695785330594281969873196573507366270586760515199701823839803686792469554291347368268156457621875485594565273683468259511985085753078147253796864 : Int) = (23992873629626920839961299797158631423973349207902967434723992368301559648090499367160007537597969612961988837717351971991562550037745399131739867 : Int) * 1 * 480408362921391570661188563939746393147014732541173521030399403647679607373584939108582694736536312915243750971189130547366936519023970171506156294507593728 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS001G006082E0LogY) * q11EdgeS001G006082E0LogP6) / ((1 : Rat) - (q11EdgeS001G006082E0LogY ^ 2)))) = N3.frac (23992873629626920839961299797158631423973349207902967434723992368301559648090499367160007537597969612961988837717351971991562550037745399131739867) (240204181460695785330594281969873196573507366270586760515199701823839803686792469554291347368268156457621875485594565273683468259511985085753078147253796864) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge61 : (q11EdgeS001G006082E0LogK : Rat) = (3 : Rat) := by simp only [q11EdgeS001G006082E0LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS001G006082E0LogK : Rat) = N3.frac (3) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (3 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS001G006082E0LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((794642641323 : Int) * 549755813888 - (397321320661 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge71 : (q11EdgeS001G006082E0LogUp - q11EdgeS001G006082E0LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (794642641322 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (397321320661 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 549755813888 * (794642641322 : Int) = (1 : Int) * 1099511627776 * (397321320661 : Int) := rfl
  have hBridge77 : ((q11EdgeS001G006082E0LogUp - q11EdgeS001G006082E0LogDown) / q11EdgeS001G006082E0LogDown) = N3.frac (1) (794642641322) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (3360152950438695007873083116489806368295205824001528323677300968529189479764416726841048405506385109289468181320950564564582820218355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (240204181460695785330594281969873196573507366270586760515199701823839803686792469554291347368268156457621875485594565273683468259511985085753078147253796864 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (13211229980338268193182685508343025811542905144882271828335983600311189202773585825486024105254748605169203151707701090052590754273159179716419298098958827520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-1091138702945731216682007450073955533450046930937690245364585815684879675240370573704527494751700924579173659856054012195812546533176 : Int) * 240204181460695785330594281969873196573507366270586760515199701823839803686792469554291347368268156457621875485594565273683468259511985085753078147253796864 - (23992873629626920839961299797158631423973349207902967434723992368301559648090499367160007537597969612961988837717351971991562550037745399131739867 : Int) * 3360152950438695007873083116489806368295205824001528323677300968529189479764416726841048405506385109289468181320950564564582820218355) * (13211229980338268193182685508343025811542905144882271828335983600311189202773585825486024105254748605169203151707701090052590754273159179716419298098958827520 : Int) = (-4290067911228894978039881903733180960173503017576624461644018886577736866412900869206441863453393669847435216320068354663908607596015722615277220172326103309 : Int) * 3360152950438695007873083116489806368295205824001528323677300968529189479764416726841048405506385109289468181320950564564582820218355 * 240204181460695785330594281969873196573507366270586760515199701823839803686792469554291347368268156457621875485594565273683468259511985085753078147253796864 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS001G006082E0LogY * q11EdgeS001G006082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS001G006082E0LogY) * q11EdgeS001G006082E0LogP6) / ((1 : Rat) - (q11EdgeS001G006082E0LogY ^ 2))))) = N3.frac (-4290067911228894978039881903733180960173503017576624461644018886577736866412900869206441863453393669847435216320068354663908607596015722615277220172326103309) (13211229980338268193182685508343025811542905144882271828335983600311189202773585825486024105254748605169203151707701090052590754273159179716419298098958827520) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (3 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (2079441541679835928251 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS001G006082E0LogK : Rat) * L2.lo) = N3.frac (2079441541679835928251) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (13211229980338268193182685508343025811542905144882271828335983600311189202773585825486024105254748605169203151707701090052590754273159179716419298098958827520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (1259921072038485354727047491869261342195787920463778670152281150847548408772810537861444864774203167454643550081987484936961245944324415179864816484352000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-4290067911228894978039881903733180960173503017576624461644018886577736866412900869206441863453393669847435216320068354663908607596015722615277220172326103309 : Int) * 1000000000000000000000 + (2079441541679835928251 : Int) * 13211229980338268193182685508343025811542905144882271828335983600311189202773585825486024105254748605169203151707701090052590754273159179716419298098958827520) * (1259921072038485354727047491869261342195787920463778670152281150847548408772810537861444864774203167454643550081987484936961245944324415179864816484352000000000000000000000 : Int) = (2210799458176859086216346204790510996109908867075588096841442988160571176964553470417713409366015840346950234988203344646609328069044333918690021879721150966050869224900227 : Int) * 13211229980338268193182685508343025811542905144882271828335983600311189202773585825486024105254748605169203151707701090052590754273159179716419298098958827520 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS001G006082E0LogY * q11EdgeS001G006082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS001G006082E0LogY) * q11EdgeS001G006082E0LogP6) / ((1 : Rat) - (q11EdgeS001G006082E0LogY ^ 2))))) + ((q11EdgeS001G006082E0LogK : Rat) * L2.lo)) = N3.frac (2210799458176859086216346204790510996109908867075588096841442988160571176964553470417713409366015840346950234988203344646609328069044333918690021879721150966050869224900227) (1259921072038485354727047491869261342195787920463778670152281150847548408772810537861444864774203167454643550081987484936961245944324415179864816484352000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (3360152950438695007873083116489806368295205824001528323677300968529189479764416726841048405506385109289468181320950564564582820218355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (240204181460695785330594281969873196573507366270586760515199701823839803686792469554291347368268156457621875485594565273683468259511985085753078147253796864 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (13211229980338268193182685508343025811542905144882271828335983600311189202773585825486024105254748605169203151707701090052590754273159179716419298098958827520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-1091138702945731216682007450073955533450046930937690245364585815684879675240370573704527494751700924579173659856054012195812546533176 : Int) * 240204181460695785330594281969873196573507366270586760515199701823839803686792469554291347368268156457621875485594565273683468259511985085753078147253796864 + (23992873629626920839961299797158631423973349207902967434723992368301559648090499367160007537597969612961988837717351971991562550037745399131739867 : Int) * 3360152950438695007873083116489806368295205824001528323677300968529189479764416726841048405506385109289468181320950564564582820218355) * (13211229980338268193182685508343025811542905144882271828335983600311189202773585825486024105254748605169203151707701090052590754273159179716419298098958827520 : Int) = (-4290067908589678878780920611337437982486053560939556048774692468758097705899729307916486933065792840711658558894249582514999890676943842111125226267834717939 : Int) * 3360152950438695007873083116489806368295205824001528323677300968529189479764416726841048405506385109289468181320950564564582820218355 * 240204181460695785330594281969873196573507366270586760515199701823839803686792469554291347368268156457621875485594565273683468259511985085753078147253796864 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS001G006082E0LogY * q11EdgeS001G006082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS001G006082E0LogY) * q11EdgeS001G006082E0LogP6) / ((1 : Rat) - (q11EdgeS001G006082E0LogY ^ 2))))) = N3.frac (-4290067908589678878780920611337437982486053560939556048774692468758097705899729307916486933065792840711658558894249582514999890676943842111125226267834717939) (13211229980338268193182685508343025811542905144882271828335983600311189202773585825486024105254748605169203151707701090052590754273159179716419298098958827520) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (13211229980338268193182685508343025811542905144882271828335983600311189202773585825486024105254748605169203151707701090052590754273159179716419298098958827520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (794642641322 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (13211229980338268193182685508343025811542905144882271828335983600311189202773585825486024105254748605169203151707701090052590754273159179716419298098958827520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-4290067908589678878780920611337437982486053560939556048774692468758097705899729307916486933065792840711658558894249582514999890676943842111125226267834717939 : Int) * 794642641322 + (1 : Int) * 13211229980338268193182685508343025811542905144882271828335983600311189202773585825486024105254748605169203151707701090052590754273159179716419298098958827520) * (13211229980338268193182685508343025811542905144882271828335983600311189202773585825486024105254748605169203151707701090052590754273159179716419298098958827520 : Int) = (-4290067908573053506200411307631121158097430035816637141563290527761245815844505250785891245048297926839271252235405823830320885647831704225110309053721089779 : Int) * 13211229980338268193182685508343025811542905144882271828335983600311189202773585825486024105254748605169203151707701090052590754273159179716419298098958827520 * 794642641322 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS001G006082E0LogY * q11EdgeS001G006082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS001G006082E0LogY) * q11EdgeS001G006082E0LogP6) / ((1 : Rat) - (q11EdgeS001G006082E0LogY ^ 2))))) + ((q11EdgeS001G006082E0LogUp - q11EdgeS001G006082E0LogDown) / q11EdgeS001G006082E0LogDown)) = N3.frac (-4290067908573053506200411307631121158097430035816637141563290527761245815844505250785891245048297926839271252235405823830320885647831704225110309053721089779) (13211229980338268193182685508343025811542905144882271828335983600311189202773585825486024105254748605169203151707701090052590754273159179716419298098958827520) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (3 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (1039720770839917964127 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS001G006082E0LogK : Rat) * L2.hi) = N3.frac (1039720770839917964127) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (13211229980338268193182685508343025811542905144882271828335983600311189202773585825486024105254748605169203151707701090052590754273159179716419298098958827520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (1259921072038485354727047491869261342195787920463778670152281150847548408772810537861444864774203167454643550081987484936961245944324415179864816484352000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-4290067908573053506200411307631121158097430035816637141563290527761245815844505250785891245048297926839271252235405823830320885647831704225110309053721089779 : Int) * 500000000000000000000 + (1039720770839917964127 : Int) * 13211229980338268193182685508343025811542905144882271828335983600311189202773585825486024105254748605169203151707701090052590754273159179716419298098958827520) * (1259921072038485354727047491869261342195787920463778670152281150847548408772810537861444864774203167454643550081987484936961245944324415179864816484352000000000000000000000 : Int) = (2210799458430139866234113566054079359934335617095139984116696005037854069769023873061058687725754810196023839228661525708267742089898055695683266373341498091023141897009533 : Int) * 13211229980338268193182685508343025811542905144882271828335983600311189202773585825486024105254748605169203151707701090052590754273159179716419298098958827520 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS001G006082E0LogY * q11EdgeS001G006082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS001G006082E0LogY) * q11EdgeS001G006082E0LogP6) / ((1 : Rat) - (q11EdgeS001G006082E0LogY ^ 2))))) + ((q11EdgeS001G006082E0LogUp - q11EdgeS001G006082E0LogDown) / q11EdgeS001G006082E0LogDown)) + ((q11EdgeS001G006082E0LogK : Rat) * L2.hi)) = N3.frac (2210799458430139866234113566054079359934335617095139984116696005037854069769023873061058687725754810196023839228661525708267742089898055695683266373341498091023141897009533) (1259921072038485354727047491869261342195787920463778670152281150847548408772810537861444864774203167454643550081987484936961245944324415179864816484352000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (1259921072038485354727047491869261342195787920463778670152281150847548408772810537861444864774203167454643550081987484936961245944324415179864816484352000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1929326975231 : Int) * 1259921072038485354727047491869261342195787920463778670152281150847548408772810537861444864774203167454643550081987484936961245944324415179864816484352000000000000000000000 ≤ (2210799458176859086216346204790510996109908867075588096841442988160571176964553470417713409366015840346950234988203344646609328069044333918690021879721150966050869224900227 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 527366522484135416967542966794365864146172809068649169734907336710641225106309065799501932148967604180591259856342433908052332896947583307506380573514135889752019961905152 rfl
  have hInt115 : (2210799458176859086216346204790510996109908867075588096841442988160571176964553470417713409366015840346950234988203344646609328069044333918690021879721150966050869224900227 : Int) * 1099511627776 < ((1929326975231 : Int)+1) * 1259921072038485354727047491869261342195787920463778670152281150847548408772810537861444864774203167454643550081987484936961245944324415179864816484352000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 732554549554349937759504525074895478049615111395129500417373814136907183666501472061942932625235563274052290225645051028908913047376831872358435910837864110247980038094847 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS001G006082E0LogY * q11EdgeS001G006082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS001G006082E0LogY) * q11EdgeS001G006082E0LogP6) / ((1 : Rat) - (q11EdgeS001G006082E0LogY ^ 2))))) + ((q11EdgeS001G006082E0LogK : Rat) * L2.lo))) = N3.frac (1929326975231) 1099511627776 := root129_rdn_cert (1929326975231 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (1259921072038485354727047491869261342195787920463778670152281150847548408772810537861444864774203167454643550081987484936961245944324415179864816484352000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1929326975453 : Int)-1) * 1259921072038485354727047491869261342195787920463778670152281150847548408772810537861444864774203167454643550081987484936961245944324415179864816484352000000000000000000000 < (2210799458430139866234113566054079359934335617095139984116696005037854069769023873061058687725754810196023839228661525708267742089898055695683266373341498091023141897009533 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 569972323689237606480347138540057822951977790679869015076886902883812986313880381740608858266371240765757466897286884995033819410913348693438652264147360466776175419588607 rfl
  have hInt119 : (2210799458430139866234113566054079359934335617095139984116696005037854069769023873061058687725754810196023839228661525708267742089898055695683266373341498091023141897009533 : Int) * 1099511627776 ≤ (1929326975453 : Int) * 1259921072038485354727047491869261342195787920463778670152281150847548408772810537861444864774203167454643550081987484936961245944324415179864816484352000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 689948748349247748246700353329203519243810129783909655075394247963735422458930156120836006507831926688886083184700599941927426533411066486426164220204639533223824580411392 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS001G006082E0LogY * q11EdgeS001G006082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS001G006082E0LogY) * q11EdgeS001G006082E0LogP6) / ((1 : Rat) - (q11EdgeS001G006082E0LogY ^ 2))))) + ((q11EdgeS001G006082E0LogUp - q11EdgeS001G006082E0LogDown) / q11EdgeS001G006082E0LogDown)) + ((q11EdgeS001G006082E0LogK : Rat) * L2.hi))) = N3.frac (1929326975453) 1099511627776 := root129_rup_cert (1929326975453 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS001G006082E0LogPositive.lo = N3.frac (1929326975231) (1099511627776) := rfl
  have hBridge122 : q11EdgeS001G006082E0LogPositive.hi = N3.frac (1929326975453) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1929326975231 : Int) * 1099511627776 = (1929326975231 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS001G006082E0LogY * q11EdgeS001G006082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS001G006082E0LogY) * q11EdgeS001G006082E0LogP6) / ((1 : Rat) - (q11EdgeS001G006082E0LogY ^ 2))))) + ((q11EdgeS001G006082E0LogK : Rat) * L2.lo))) = q11EdgeS001G006082E0LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1929326975453 : Int) * 1099511627776 = (1929326975453 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS001G006082E0LogY * q11EdgeS001G006082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS001G006082E0LogY) * q11EdgeS001G006082E0LogP6) / ((1 : Rat) - (q11EdgeS001G006082E0LogY ^ 2))))) + ((q11EdgeS001G006082E0LogUp - q11EdgeS001G006082E0LogDown) / q11EdgeS001G006082E0LogDown)) + ((q11EdgeS001G006082E0LogK : Rat) * L2.hi))) = q11EdgeS001G006082E0LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS001G006082E0LogValue : QI := ⟨((1929326975231 : Rat) / 1099511627776), ((1929326975453 : Rat) / 1099511627776)⟩
theorem q11EdgeS001G006082E0LogValue_exact : logI q11EdgeS001G006082E0LogArgument = q11EdgeS001G006082E0LogValue := by
  refine q11LogI082_exact q11EdgeS001G006082E0LogArgument q11EdgeS001G006082E0LogK q11EdgeS001G006082E0LogPositive q11EdgeS001G006082E0LogValue q11EdgeS001G006082E0LogK_exact q11EdgeS001G006082E0LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G006082E0LogArgument = N3.frac (144912921188270226454589200872996730746397121) (25063694290973776644765473509653828025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25063694290973776644765473509653828025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25063694290973776644765473509653828024999999 rfl
  have hInt7 : (0 : Int) * 25063694290973776644765473509653828025000000 < (144912921188270226454589200872996730746397121 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 144912921188270226454589200872996730746397120 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G006082E0LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G006082E0LogPositive.lo = N3.frac (1929326975231) (1099511627776) := rfl
  have hBridge10 : q11EdgeS001G006082E0LogPositive.hi = N3.frac (1929326975453) (1099511627776) := rfl
  have hBridge11 : q11EdgeS001G006082E0LogValue.lo = N3.frac (1929326975231) (1099511627776) := rfl
  have hBridge12 : q11EdgeS001G006082E0LogValue.hi = N3.frac (1929326975453) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1929326975231 : Int) * 1099511627776 = (1929326975231 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS001G006082E0LogPositive.lo = q11EdgeS001G006082E0LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1929326975453 : Int) * 1099511627776 = (1929326975453 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS001G006082E0LogPositive.hi = q11EdgeS001G006082E0LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G006082E0AtanMagnitude : Rat := ((12031043920330355969761 : Rat) / 408538095350000000000)
def q11EdgeS001G006082E0AtanReduced : Rat := ((408538095350000000000 : Rat) / 12031043920330355969761)
def q11EdgeS001G006082E0AtanRatio : Rat := ((408538095350000000000 : Rat) / 12031043920330355969761)
def q11EdgeS001G006082E0AtanDown : Rat := ((18668055291 : Rat) / 549755813888)
def q11EdgeS001G006082E0AtanUp : Rat := ((37336110583 : Rat) / 1099511627776)
def q11EdgeS001G006082E0AtanIndex : Nat := 0
theorem q11EdgeS001G006082E0AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G006082E0AtanArgument = q11EdgeS001G006082E0AtanMagnitude := by
  have hBridge1 : q11EdgeS001G006082E0AtanArgument = N3.frac (12031043920330355969761) (408538095350000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (408538095350000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 408538095349999999999 rfl
  have hInt5 : (0 : Int) * 408538095350000000000 ≤ (12031043920330355969761 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12031043920330355969761 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G006082E0AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G006082E0AtanMagnitude = N3.frac (12031043920330355969761) (408538095350000000000) := rfl
  have hInt8 : (408538095350000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (408538095350000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (12031043920330355969761 : Int) * 408538095350000000000 = (12031043920330355969761 : Int) * 408538095350000000000 := rfl
  have hBridge11 : q11EdgeS001G006082E0AtanArgument = q11EdgeS001G006082E0AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G006082E0AtanReduced_exact : q11AtanPArg082 q11EdgeS001G006082E0AtanMagnitude = q11EdgeS001G006082E0AtanReduced := by
  have hBridge1 : q11EdgeS001G006082E0AtanMagnitude = N3.frac (12031043920330355969761) (408538095350000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (408538095350000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 408538095349999999999 rfl
  have hInt5 : (1 : Int) * 408538095350000000000 < (12031043920330355969761 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11622505824980355969760 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G006082E0AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (408538095350000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (12031043920330355969761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (12031043920330355969761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 408538095350000000000 * (12031043920330355969761 : Int) = (408538095350000000000 : Int) * 1 * (12031043920330355969761 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G006082E0AtanMagnitude) = N3.frac (408538095350000000000) (12031043920330355969761) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G006082E0AtanReduced = N3.frac (408538095350000000000) (12031043920330355969761) := rfl
  have hInt14 : (12031043920330355969761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (12031043920330355969761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (408538095350000000000 : Int) * 12031043920330355969761 = (408538095350000000000 : Int) * 12031043920330355969761 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G006082E0AtanMagnitude) = q11EdgeS001G006082E0AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G006082E0AtanIndex_exact : atIdx q11EdgeS001G006082E0AtanReduced = q11EdgeS001G006082E0AtanIndex := by
  have hBridge1 : q11EdgeS001G006082E0AtanReduced = N3.frac (408538095350000000000) (12031043920330355969761) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (12031043920330355969761 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12031043920330355969760 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (408538095350000000000 : Int) * 8 < (1 : Int) * 12031043920330355969761 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8762739157530355969760 rfl
  have hBridge13 : q11EdgeS001G006082E0AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS001G006082E0AtanIndex]
theorem q11EdgeS001G006082E0AtanRatio_exact : (q11EdgeS001G006082E0AtanReduced - (q11EdgeS001G006082E0AtanIndex : Rat) / 4) / (1 + q11EdgeS001G006082E0AtanReduced * ((q11EdgeS001G006082E0AtanIndex : Rat) / 4)) = q11EdgeS001G006082E0AtanRatio := by
  have hBridge1 : q11EdgeS001G006082E0AtanReduced = N3.frac (408538095350000000000) (12031043920330355969761) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS001G006082E0AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS001G006082E0AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS001G006082E0AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G006082E0AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (12031043920330355969761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (12031043920330355969761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((408538095350000000000 : Int) * 1 - (0 : Int) * 12031043920330355969761) * (12031043920330355969761 : Int) = (408538095350000000000 : Int) * 12031043920330355969761 * 1 := rfl
  have hBridge16 : (q11EdgeS001G006082E0AtanReduced - ((q11EdgeS001G006082E0AtanIndex : Rat) / (4 : Rat))) = N3.frac (408538095350000000000) (12031043920330355969761) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (12031043920330355969761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (408538095350000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 12031043920330355969761 * 1 := rfl
  have hBridge22 : (q11EdgeS001G006082E0AtanReduced * ((q11EdgeS001G006082E0AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G006082E0AtanReduced * ((q11EdgeS001G006082E0AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (12031043920330355969761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (12031043920330355969761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (408538095350000000000 : Int) * 1 * (12031043920330355969761 : Int) = (408538095350000000000 : Int) * 12031043920330355969761 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G006082E0AtanReduced - ((q11EdgeS001G006082E0AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G006082E0AtanReduced * ((q11EdgeS001G006082E0AtanIndex : Rat) / (4 : Rat))))) = N3.frac (408538095350000000000) (12031043920330355969761) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G006082E0AtanRatio = N3.frac (408538095350000000000) (12031043920330355969761) := rfl
  have hInt35 : (12031043920330355969761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (12031043920330355969761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (408538095350000000000 : Int) * 12031043920330355969761 = (408538095350000000000 : Int) * 12031043920330355969761 := rfl
  have hBridge38 : ((q11EdgeS001G006082E0AtanReduced - ((q11EdgeS001G006082E0AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G006082E0AtanReduced * ((q11EdgeS001G006082E0AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G006082E0AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G006082E0AtanDown_exact : rdn q11EdgeS001G006082E0AtanRatio = q11EdgeS001G006082E0AtanDown := by
  have hBridge1 : q11EdgeS001G006082E0AtanRatio = N3.frac (408538095350000000000) (12031043920330355969761) := rfl
  have hInt2 : 0 < (12031043920330355969761 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (37336110582 : Int) * 12031043920330355969761 ≤ (408538095350000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 432227983179455889098 rfl
  have hInt4 : (408538095350000000000 : Int) * 1099511627776 < ((37336110582 : Int)+1) * 12031043920330355969761 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11598815937150900080662 rfl
  have hBridge5 : (rdn q11EdgeS001G006082E0AtanRatio) = N3.frac (37336110582) 1099511627776 := root129_rdn_cert (37336110582 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G006082E0AtanDown = N3.frac (18668055291) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (37336110582 : Int) * 549755813888 = (18668055291 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G006082E0AtanRatio) = q11EdgeS001G006082E0AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G006082E0AtanUp_exact : rup q11EdgeS001G006082E0AtanRatio = q11EdgeS001G006082E0AtanUp := by
  have hBridge1 : q11EdgeS001G006082E0AtanRatio = N3.frac (408538095350000000000) (12031043920330355969761) := rfl
  have hInt2 : 0 < (12031043920330355969761 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((37336110583 : Int)-1) * 12031043920330355969761 < (408538095350000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 432227983179455889097 rfl
  have hInt4 : (408538095350000000000 : Int) * 1099511627776 ≤ (37336110583 : Int) * 12031043920330355969761 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 11598815937150900080663 rfl
  have hBridge5 : (rup q11EdgeS001G006082E0AtanRatio) = N3.frac (37336110583) 1099511627776 := root129_rup_cert (37336110583 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G006082E0AtanUp = N3.frac (37336110583) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (37336110583 : Int) * 1099511627776 = (37336110583 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G006082E0AtanRatio) = q11EdgeS001G006082E0AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G006082E0AtanH0 : Rat := ((970492529610455140166106953819926319574507520924887413573051907076174396866075070921346186291736116949399192931124365813 : Rat) / (385 * 2 ^ 390))
def q11EdgeS001G006082E0AtanH1 : Rat := ((3210103646779453179253725148464727129271121202871996581221907928502511176481504110335462070198601 : Rat) / (1155 * 2 ^ 312))
def q11EdgeS001G006082E0AtanH2 : Rat := ((2123988628884734571985140316030445653402703683242967532015337501769180613 : Rat) / (385 * 2 ^ 234))
def q11EdgeS001G006082E0AtanH3 : Rat := ((1003882098746002975650686029045521366712466353431 : Rat) / (77 * 2 ^ 156))
def q11EdgeS001G006082E0AtanH4 : Rat := ((3321409537345099732589855 : Rat) / (99 * 2 ^ 78))
def q11EdgeS001G006082E0AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G006082E0AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G006082E0AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G006082E0AtanP1 : Rat := ((348496288347833094681 : Rat) / (1 * 2 ^ 78))
def q11EdgeS001G006082E0AtanP2 : Rat := ((121449662992216028800749950011361510491761 : Rat) / (1 * 2 ^ 156))
def q11EdgeS001G006082E0AtanP3 : Rat := ((42324756773882471057709468907002124478559688387767878783423241 : Rat) / (1 * 2 ^ 234))
def q11EdgeS001G006082E0AtanP4 : Rat := ((14750020640922847642159341359924157502211482537192810207149276244554395280048881121 : Rat) / (1 * 2 ^ 312))
def q11EdgeS001G006082E0AtanP5 : Rat := ((5140327446415538623822903935589788641583152230634399369724798689849604396254468613321720825268906417401 : Rat) / (1 * 2 ^ 390))
def q11EdgeS001G006082E0AtanP6 : Rat := ((1791385035968310119283309391143437019100661473859579029031323309624903037963285614767901480325387386013236090657170538944081 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS001G006082E0AtanH6_exact : hsum (-q11EdgeS001G006082E0AtanDown ^ 2) 6 0 = q11EdgeS001G006082E0AtanH6 := by
  have hBridge1 : q11EdgeS001G006082E0AtanDown = N3.frac (18668055291) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (18668055291 : Int) * (18668055291 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (348496288347833094681 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G006082E0AtanDown * q11EdgeS001G006082E0AtanDown) = N3.frac (348496288347833094681) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G006082E0AtanDown ^ 2) = (q11EdgeS001G006082E0AtanDown * q11EdgeS001G006082E0AtanDown) := pow_two q11EdgeS001G006082E0AtanDown
  have hBridge8 : (q11EdgeS001G006082E0AtanDown ^ 2) = N3.frac (348496288347833094681) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G006082E0AtanDown ^ 2)) = N3.frac (-348496288347833094681) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (348496288347833094681) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G006082E0AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G006082E0AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G006082E0AtanH5_exact : hsum (-q11EdgeS001G006082E0AtanDown ^ 2) 5 1 = q11EdgeS001G006082E0AtanH5 := by
  have hBridge1 : q11EdgeS001G006082E0AtanDown = N3.frac (18668055291) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (18668055291 : Int) * (18668055291 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (348496288347833094681 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G006082E0AtanDown * q11EdgeS001G006082E0AtanDown) = N3.frac (348496288347833094681) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G006082E0AtanDown ^ 2) = (q11EdgeS001G006082E0AtanDown * q11EdgeS001G006082E0AtanDown) := pow_two q11EdgeS001G006082E0AtanDown
  have hBridge8 : (q11EdgeS001G006082E0AtanDown ^ 2) = N3.frac (348496288347833094681) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G006082E0AtanDown ^ 2)) = N3.frac (-348496288347833094681) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (348496288347833094681) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G006082E0AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G006082E0AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-348496288347833094681 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G006082E0AtanDown ^ 2)) * q11EdgeS001G006082E0AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G006082E0AtanDown ^ 2)) * q11EdgeS001G006082E0AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G006082E0AtanDown ^ 2)) * q11EdgeS001G006082E0AtanH6)) = q11EdgeS001G006082E0AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G006082E0AtanDown ^ 2) 5 0 q11EdgeS001G006082E0AtanH6 q11EdgeS001G006082E0AtanH5 q11EdgeS001G006082E0AtanH6_exact hBridge33
private theorem root158SharedFracBridge_5b90db1f02f78abe : q11EdgeS001G006082E0AtanH4 = N3.frac (3321409537345099732589855) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS001G006082E0AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G006082E0AtanH4_exact : hsum (-q11EdgeS001G006082E0AtanDown ^ 2) 4 2 = q11EdgeS001G006082E0AtanH4 := by
  have hBridge1 : q11EdgeS001G006082E0AtanDown = N3.frac (18668055291) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (18668055291 : Int) * (18668055291 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (348496288347833094681 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G006082E0AtanDown * q11EdgeS001G006082E0AtanDown) = N3.frac (348496288347833094681) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G006082E0AtanDown ^ 2) = (q11EdgeS001G006082E0AtanDown * q11EdgeS001G006082E0AtanDown) := pow_two q11EdgeS001G006082E0AtanDown
  have hBridge8 : (q11EdgeS001G006082E0AtanDown ^ 2) = N3.frac (348496288347833094681) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G006082E0AtanDown ^ 2)) = N3.frac (-348496288347833094681) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (348496288347833094681) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G006082E0AtanH4 = N3.frac (3321409537345099732589855) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_5b90db1f02f78abe
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G006082E0AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-348496288347833094681 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-348496288347833094681 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G006082E0AtanDown ^ 2)) * q11EdgeS001G006082E0AtanH5) = N3.frac (-348496288347833094681) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-348496288347833094681 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3321409537345099732589855 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G006082E0AtanDown ^ 2)) * q11EdgeS001G006082E0AtanH5)) = N3.frac (3321409537345099732589855) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3321409537345099732589855 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3321409537345099732589855 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G006082E0AtanDown ^ 2)) * q11EdgeS001G006082E0AtanH5)) = q11EdgeS001G006082E0AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G006082E0AtanDown ^ 2) 4 1 q11EdgeS001G006082E0AtanH5 q11EdgeS001G006082E0AtanH4 q11EdgeS001G006082E0AtanH5_exact hBridge33
private theorem root158SharedFracBridge_a0132d5970a5e9dc : q11EdgeS001G006082E0AtanH3 = N3.frac (1003882098746002975650686029045521366712466353431) (((77 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS001G006082E0AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G006082E0AtanH3_exact : hsum (-q11EdgeS001G006082E0AtanDown ^ 2) 3 3 = q11EdgeS001G006082E0AtanH3 := by
  have hBridge1 : q11EdgeS001G006082E0AtanDown = N3.frac (18668055291) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (18668055291 : Int) * (18668055291 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (348496288347833094681 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G006082E0AtanDown * q11EdgeS001G006082E0AtanDown) = N3.frac (348496288347833094681) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G006082E0AtanDown ^ 2) = (q11EdgeS001G006082E0AtanDown * q11EdgeS001G006082E0AtanDown) := pow_two q11EdgeS001G006082E0AtanDown
  have hBridge8 : (q11EdgeS001G006082E0AtanDown ^ 2) = N3.frac (348496288347833094681) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G006082E0AtanDown ^ 2)) = N3.frac (-348496288347833094681) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (348496288347833094681) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G006082E0AtanH3 = N3.frac (1003882098746002975650686029045521366712466353431) (((77 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_a0132d5970a5e9dc
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G006082E0AtanH4 = N3.frac (3321409537345099732589855) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_5b90db1f02f78abe
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-348496288347833094681 : Int) * (3321409537345099732589855 : Int) * (((11 * 2 ^ 156 : Nat) : Int) : Int) = (-128610988427540087763899063846172757283895695 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G006082E0AtanDown ^ 2)) * q11EdgeS001G006082E0AtanH4) = N3.frac (-128610988427540087763899063846172757283895695) (((11 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 156 : Nat) : Int) + (-128610988427540087763899063846172757283895695 : Int) * 7) * (((77 * 2 ^ 156 : Nat) : Int) : Int) = (1003882098746002975650686029045521366712466353431 : Int) * 7 * ((11 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G006082E0AtanDown ^ 2)) * q11EdgeS001G006082E0AtanH4)) = N3.frac (1003882098746002975650686029045521366712466353431) (((77 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (1003882098746002975650686029045521366712466353431 : Int) * ((77 * 2 ^ 156 : Nat) : Int) = (1003882098746002975650686029045521366712466353431 : Int) * ((77 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G006082E0AtanDown ^ 2)) * q11EdgeS001G006082E0AtanH4)) = q11EdgeS001G006082E0AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G006082E0AtanDown ^ 2) 3 2 q11EdgeS001G006082E0AtanH4 q11EdgeS001G006082E0AtanH3 q11EdgeS001G006082E0AtanH4_exact hBridge33
private theorem root158SharedFracBridge_7533253d3ae9b9d7 : q11EdgeS001G006082E0AtanH2 = N3.frac (2123988628884734571985140316030445653402703683242967532015337501769180613) (((385 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS001G006082E0AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G006082E0AtanH2_exact : hsum (-q11EdgeS001G006082E0AtanDown ^ 2) 2 4 = q11EdgeS001G006082E0AtanH2 := by
  have hBridge1 : q11EdgeS001G006082E0AtanDown = N3.frac (18668055291) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (18668055291 : Int) * (18668055291 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (348496288347833094681 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G006082E0AtanDown * q11EdgeS001G006082E0AtanDown) = N3.frac (348496288347833094681) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G006082E0AtanDown ^ 2) = (q11EdgeS001G006082E0AtanDown * q11EdgeS001G006082E0AtanDown) := pow_two q11EdgeS001G006082E0AtanDown
  have hBridge8 : (q11EdgeS001G006082E0AtanDown ^ 2) = N3.frac (348496288347833094681) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G006082E0AtanDown ^ 2)) = N3.frac (-348496288347833094681) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (348496288347833094681) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G006082E0AtanH2 = N3.frac (2123988628884734571985140316030445653402703683242967532015337501769180613) (((385 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_7533253d3ae9b9d7
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G006082E0AtanH3 = N3.frac (1003882098746002975650686029045521366712466353431) (((77 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_a0132d5970a5e9dc
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-348496288347833094681 : Int) * (1003882098746002975650686029045521366712466353431 : Int) * (((77 * 2 ^ 234 : Nat) : Int) : Int) = (-349849185351814908952897910175637190447576037102305394943991832200511 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((77 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G006082E0AtanDown ^ 2)) * q11EdgeS001G006082E0AtanH3) = N3.frac (-349849185351814908952897910175637190447576037102305394943991832200511) (((77 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 234 : Nat) : Int) + (-349849185351814908952897910175637190447576037102305394943991832200511 : Int) * 5) * (((385 * 2 ^ 234 : Nat) : Int) : Int) = (2123988628884734571985140316030445653402703683242967532015337501769180613 : Int) * 5 * ((77 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G006082E0AtanDown ^ 2)) * q11EdgeS001G006082E0AtanH3)) = N3.frac (2123988628884734571985140316030445653402703683242967532015337501769180613) (((385 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (2123988628884734571985140316030445653402703683242967532015337501769180613 : Int) * ((385 * 2 ^ 234 : Nat) : Int) = (2123988628884734571985140316030445653402703683242967532015337501769180613 : Int) * ((385 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G006082E0AtanDown ^ 2)) * q11EdgeS001G006082E0AtanH3)) = q11EdgeS001G006082E0AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G006082E0AtanDown ^ 2) 2 3 q11EdgeS001G006082E0AtanH3 q11EdgeS001G006082E0AtanH2 q11EdgeS001G006082E0AtanH3_exact hBridge33
private theorem root158SharedFracBridge_819aab24cabdb934 : q11EdgeS001G006082E0AtanH1 = N3.frac (3210103646779453179253725148464727129271121202871996581221907928502511176481504110335462070198601) (((1155 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS001G006082E0AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G006082E0AtanH1_exact : hsum (-q11EdgeS001G006082E0AtanDown ^ 2) 1 5 = q11EdgeS001G006082E0AtanH1 := by
  have hBridge1 : q11EdgeS001G006082E0AtanDown = N3.frac (18668055291) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (18668055291 : Int) * (18668055291 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (348496288347833094681 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G006082E0AtanDown * q11EdgeS001G006082E0AtanDown) = N3.frac (348496288347833094681) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G006082E0AtanDown ^ 2) = (q11EdgeS001G006082E0AtanDown * q11EdgeS001G006082E0AtanDown) := pow_two q11EdgeS001G006082E0AtanDown
  have hBridge8 : (q11EdgeS001G006082E0AtanDown ^ 2) = N3.frac (348496288347833094681) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G006082E0AtanDown ^ 2)) = N3.frac (-348496288347833094681) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (348496288347833094681) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G006082E0AtanH1 = N3.frac (3210103646779453179253725148464727129271121202871996581221907928502511176481504110335462070198601) (((1155 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_819aab24cabdb934
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G006082E0AtanH2 = N3.frac (2123988628884734571985140316030445653402703683242967532015337501769180613) (((385 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_7533253d3ae9b9d7
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-348496288347833094681 : Int) * (2123988628884734571985140316030445653402703683242967532015337501769180613 : Int) * (((385 * 2 ^ 312 : Nat) : Int) : Int) = (-740202153659333116054321443108618526867465067812749527086704837124652664429113949169418619453 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((385 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G006082E0AtanDown ^ 2)) * q11EdgeS001G006082E0AtanH2) = N3.frac (-740202153659333116054321443108618526867465067812749527086704837124652664429113949169418619453) (((385 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 312 : Nat) : Int) + (-740202153659333116054321443108618526867465067812749527086704837124652664429113949169418619453 : Int) * 3) * (((1155 * 2 ^ 312 : Nat) : Int) : Int) = (3210103646779453179253725148464727129271121202871996581221907928502511176481504110335462070198601 : Int) * 3 * ((385 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G006082E0AtanDown ^ 2)) * q11EdgeS001G006082E0AtanH2)) = N3.frac (3210103646779453179253725148464727129271121202871996581221907928502511176481504110335462070198601) (((1155 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (3210103646779453179253725148464727129271121202871996581221907928502511176481504110335462070198601 : Int) * ((1155 * 2 ^ 312 : Nat) : Int) = (3210103646779453179253725148464727129271121202871996581221907928502511176481504110335462070198601 : Int) * ((1155 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G006082E0AtanDown ^ 2)) * q11EdgeS001G006082E0AtanH2)) = q11EdgeS001G006082E0AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G006082E0AtanDown ^ 2) 1 4 q11EdgeS001G006082E0AtanH2 q11EdgeS001G006082E0AtanH1 q11EdgeS001G006082E0AtanH2_exact hBridge33
private theorem root158SharedFracBridge_a4283a0faff142be : q11EdgeS001G006082E0AtanH0 = N3.frac (970492529610455140166106953819926319574507520924887413573051907076174396866075070921346186291736116949399192931124365813) (((385 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS001G006082E0AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G006082E0AtanH0_exact : hsum (-q11EdgeS001G006082E0AtanDown ^ 2) 0 6 = q11EdgeS001G006082E0AtanH0 := by
  have hBridge1 : q11EdgeS001G006082E0AtanDown = N3.frac (18668055291) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (18668055291 : Int) * (18668055291 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (348496288347833094681 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G006082E0AtanDown * q11EdgeS001G006082E0AtanDown) = N3.frac (348496288347833094681) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G006082E0AtanDown ^ 2) = (q11EdgeS001G006082E0AtanDown * q11EdgeS001G006082E0AtanDown) := pow_two q11EdgeS001G006082E0AtanDown
  have hBridge8 : (q11EdgeS001G006082E0AtanDown ^ 2) = N3.frac (348496288347833094681) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G006082E0AtanDown ^ 2)) = N3.frac (-348496288347833094681) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (348496288347833094681) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G006082E0AtanH0 = N3.frac (970492529610455140166106953819926319574507520924887413573051907076174396866075070921346186291736116949399192931124365813) (((385 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_a4283a0faff142be
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G006082E0AtanH1 = N3.frac (3210103646779453179253725148464727129271121202871996581221907928502511176481504110335462070198601) (((1155 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_819aab24cabdb934
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-348496288347833094681 : Int) * (3210103646779453179253725148464727129271121202871996581221907928502511176481504110335462070198601 : Int) * (((385 * 2 ^ 390 : Nat) : Int) : Int) = (-372903068704827624448594247612324582657254699381192325194042404440187583616198543901334228628204440076120750035580427 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1155 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G006082E0AtanDown ^ 2)) * q11EdgeS001G006082E0AtanH1) = N3.frac (-372903068704827624448594247612324582657254699381192325194042404440187583616198543901334228628204440076120750035580427) (((385 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 390 : Nat) : Int) + (-372903068704827624448594247612324582657254699381192325194042404440187583616198543901334228628204440076120750035580427 : Int) * 1) * (((385 * 2 ^ 390 : Nat) : Int) : Int) = (970492529610455140166106953819926319574507520924887413573051907076174396866075070921346186291736116949399192931124365813 : Int) * 1 * ((385 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G006082E0AtanDown ^ 2)) * q11EdgeS001G006082E0AtanH1)) = N3.frac (970492529610455140166106953819926319574507520924887413573051907076174396866075070921346186291736116949399192931124365813) (((385 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (970492529610455140166106953819926319574507520924887413573051907076174396866075070921346186291736116949399192931124365813 : Int) * ((385 * 2 ^ 390 : Nat) : Int) = (970492529610455140166106953819926319574507520924887413573051907076174396866075070921346186291736116949399192931124365813 : Int) * ((385 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G006082E0AtanDown ^ 2)) * q11EdgeS001G006082E0AtanH1)) = q11EdgeS001G006082E0AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G006082E0AtanDown ^ 2) 0 5 q11EdgeS001G006082E0AtanH1 q11EdgeS001G006082E0AtanH0 q11EdgeS001G006082E0AtanH1_exact hBridge33
theorem q11EdgeS001G006082E0AtanP0_exact : (q11EdgeS001G006082E0AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G006082E0AtanP0 := by
  have hBridge1 : q11EdgeS001G006082E0AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G006082E0AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_14f8e57818dd2b66 : q11EdgeS001G006082E0AtanP1 = N3.frac (348496288347833094681) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS001G006082E0AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G006082E0AtanP1_exact : (q11EdgeS001G006082E0AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G006082E0AtanP1 := by
  have hBridge1 : q11EdgeS001G006082E0AtanP1 = N3.frac (348496288347833094681) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_14f8e57818dd2b66
  have hBridge2 : q11EdgeS001G006082E0AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G006082E0AtanDown = N3.frac (18668055291) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (18668055291 : Int) * (18668055291 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (348496288347833094681 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G006082E0AtanDown * q11EdgeS001G006082E0AtanDown) = N3.frac (348496288347833094681) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G006082E0AtanDown ^ 2) = (q11EdgeS001G006082E0AtanDown * q11EdgeS001G006082E0AtanDown) := pow_two q11EdgeS001G006082E0AtanDown
  have hBridge10 : (q11EdgeS001G006082E0AtanDown ^ 2) = N3.frac (348496288347833094681) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (348496288347833094681 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (348496288347833094681 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G006082E0AtanP0 * (q11EdgeS001G006082E0AtanDown ^ 2)) = N3.frac (348496288347833094681) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (348496288347833094681 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (348496288347833094681 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G006082E0AtanP0 * (q11EdgeS001G006082E0AtanDown ^ 2)) = q11EdgeS001G006082E0AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G006082E0AtanDown ^ 2) 0 q11EdgeS001G006082E0AtanP0 q11EdgeS001G006082E0AtanP1 q11EdgeS001G006082E0AtanP0_exact hBridge19
private theorem root158SharedFracBridge_5351041f0cc69d47 : q11EdgeS001G006082E0AtanP2 = N3.frac (121449662992216028800749950011361510491761) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS001G006082E0AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G006082E0AtanP2_exact : (q11EdgeS001G006082E0AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G006082E0AtanP2 := by
  have hBridge1 : q11EdgeS001G006082E0AtanP2 = N3.frac (121449662992216028800749950011361510491761) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_5351041f0cc69d47
  have hBridge2 : q11EdgeS001G006082E0AtanP1 = N3.frac (348496288347833094681) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_14f8e57818dd2b66
  have hBridge3 : q11EdgeS001G006082E0AtanDown = N3.frac (18668055291) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (18668055291 : Int) * (18668055291 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (348496288347833094681 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G006082E0AtanDown * q11EdgeS001G006082E0AtanDown) = N3.frac (348496288347833094681) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G006082E0AtanDown ^ 2) = (q11EdgeS001G006082E0AtanDown * q11EdgeS001G006082E0AtanDown) := pow_two q11EdgeS001G006082E0AtanDown
  have hBridge10 : (q11EdgeS001G006082E0AtanDown ^ 2) = N3.frac (348496288347833094681) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (348496288347833094681 : Int) * (348496288347833094681 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (121449662992216028800749950011361510491761 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G006082E0AtanP1 * (q11EdgeS001G006082E0AtanDown ^ 2)) = N3.frac (121449662992216028800749950011361510491761) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (121449662992216028800749950011361510491761 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (121449662992216028800749950011361510491761 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G006082E0AtanP1 * (q11EdgeS001G006082E0AtanDown ^ 2)) = q11EdgeS001G006082E0AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G006082E0AtanDown ^ 2) 1 q11EdgeS001G006082E0AtanP1 q11EdgeS001G006082E0AtanP2 q11EdgeS001G006082E0AtanP1_exact hBridge19
private theorem root158SharedFracBridge_291532f24964dc5a : q11EdgeS001G006082E0AtanP3 = N3.frac (42324756773882471057709468907002124478559688387767878783423241) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS001G006082E0AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G006082E0AtanP3_exact : (q11EdgeS001G006082E0AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G006082E0AtanP3 := by
  have hBridge1 : q11EdgeS001G006082E0AtanP3 = N3.frac (42324756773882471057709468907002124478559688387767878783423241) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_291532f24964dc5a
  have hBridge2 : q11EdgeS001G006082E0AtanP2 = N3.frac (121449662992216028800749950011361510491761) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_5351041f0cc69d47
  have hBridge3 : q11EdgeS001G006082E0AtanDown = N3.frac (18668055291) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (18668055291 : Int) * (18668055291 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (348496288347833094681 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G006082E0AtanDown * q11EdgeS001G006082E0AtanDown) = N3.frac (348496288347833094681) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G006082E0AtanDown ^ 2) = (q11EdgeS001G006082E0AtanDown * q11EdgeS001G006082E0AtanDown) := pow_two q11EdgeS001G006082E0AtanDown
  have hBridge10 : (q11EdgeS001G006082E0AtanDown ^ 2) = N3.frac (348496288347833094681) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (121449662992216028800749950011361510491761 : Int) * (348496288347833094681 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (42324756773882471057709468907002124478559688387767878783423241 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G006082E0AtanP2 * (q11EdgeS001G006082E0AtanDown ^ 2)) = N3.frac (42324756773882471057709468907002124478559688387767878783423241) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (42324756773882471057709468907002124478559688387767878783423241 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (42324756773882471057709468907002124478559688387767878783423241 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G006082E0AtanP2 * (q11EdgeS001G006082E0AtanDown ^ 2)) = q11EdgeS001G006082E0AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G006082E0AtanDown ^ 2) 2 q11EdgeS001G006082E0AtanP2 q11EdgeS001G006082E0AtanP3 q11EdgeS001G006082E0AtanP2_exact hBridge19
private theorem root158SharedFracBridge_d23c66d8d5304897 : q11EdgeS001G006082E0AtanP4 = N3.frac (14750020640922847642159341359924157502211482537192810207149276244554395280048881121) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS001G006082E0AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G006082E0AtanP4_exact : (q11EdgeS001G006082E0AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G006082E0AtanP4 := by
  have hBridge1 : q11EdgeS001G006082E0AtanP4 = N3.frac (14750020640922847642159341359924157502211482537192810207149276244554395280048881121) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_d23c66d8d5304897
  have hBridge2 : q11EdgeS001G006082E0AtanP3 = N3.frac (42324756773882471057709468907002124478559688387767878783423241) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_291532f24964dc5a
  have hBridge3 : q11EdgeS001G006082E0AtanDown = N3.frac (18668055291) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (18668055291 : Int) * (18668055291 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (348496288347833094681 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G006082E0AtanDown * q11EdgeS001G006082E0AtanDown) = N3.frac (348496288347833094681) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G006082E0AtanDown ^ 2) = (q11EdgeS001G006082E0AtanDown * q11EdgeS001G006082E0AtanDown) := pow_two q11EdgeS001G006082E0AtanDown
  have hBridge10 : (q11EdgeS001G006082E0AtanDown ^ 2) = N3.frac (348496288347833094681) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (42324756773882471057709468907002124478559688387767878783423241 : Int) * (348496288347833094681 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (14750020640922847642159341359924157502211482537192810207149276244554395280048881121 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G006082E0AtanP3 * (q11EdgeS001G006082E0AtanDown ^ 2)) = N3.frac (14750020640922847642159341359924157502211482537192810207149276244554395280048881121) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (14750020640922847642159341359924157502211482537192810207149276244554395280048881121 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (14750020640922847642159341359924157502211482537192810207149276244554395280048881121 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G006082E0AtanP3 * (q11EdgeS001G006082E0AtanDown ^ 2)) = q11EdgeS001G006082E0AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G006082E0AtanDown ^ 2) 3 q11EdgeS001G006082E0AtanP3 q11EdgeS001G006082E0AtanP4 q11EdgeS001G006082E0AtanP3_exact hBridge19
private theorem root158SharedFracBridge_6ff77e9ea66c1d5a : q11EdgeS001G006082E0AtanP5 = N3.frac (5140327446415538623822903935589788641583152230634399369724798689849604396254468613321720825268906417401) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS001G006082E0AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G006082E0AtanP5_exact : (q11EdgeS001G006082E0AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G006082E0AtanP5 := by
  have hBridge1 : q11EdgeS001G006082E0AtanP5 = N3.frac (5140327446415538623822903935589788641583152230634399369724798689849604396254468613321720825268906417401) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_6ff77e9ea66c1d5a
  have hBridge2 : q11EdgeS001G006082E0AtanP4 = N3.frac (14750020640922847642159341359924157502211482537192810207149276244554395280048881121) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_d23c66d8d5304897
  have hBridge3 : q11EdgeS001G006082E0AtanDown = N3.frac (18668055291) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (18668055291 : Int) * (18668055291 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (348496288347833094681 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G006082E0AtanDown * q11EdgeS001G006082E0AtanDown) = N3.frac (348496288347833094681) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G006082E0AtanDown ^ 2) = (q11EdgeS001G006082E0AtanDown * q11EdgeS001G006082E0AtanDown) := pow_two q11EdgeS001G006082E0AtanDown
  have hBridge10 : (q11EdgeS001G006082E0AtanDown ^ 2) = N3.frac (348496288347833094681) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (14750020640922847642159341359924157502211482537192810207149276244554395280048881121 : Int) * (348496288347833094681 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (5140327446415538623822903935589788641583152230634399369724798689849604396254468613321720825268906417401 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G006082E0AtanP4 * (q11EdgeS001G006082E0AtanDown ^ 2)) = N3.frac (5140327446415538623822903935589788641583152230634399369724798689849604396254468613321720825268906417401) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5140327446415538623822903935589788641583152230634399369724798689849604396254468613321720825268906417401 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (5140327446415538623822903935589788641583152230634399369724798689849604396254468613321720825268906417401 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G006082E0AtanP4 * (q11EdgeS001G006082E0AtanDown ^ 2)) = q11EdgeS001G006082E0AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G006082E0AtanDown ^ 2) 4 q11EdgeS001G006082E0AtanP4 q11EdgeS001G006082E0AtanP5 q11EdgeS001G006082E0AtanP4_exact hBridge19
private theorem root158SharedFracBridge_3ac8ef98bb4ca174 : q11EdgeS001G006082E0AtanP6 = N3.frac (1791385035968310119283309391143437019100661473859579029031323309624903037963285614767901480325387386013236090657170538944081) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS001G006082E0AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G006082E0AtanP6_exact : (q11EdgeS001G006082E0AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G006082E0AtanP6 := by
  have hBridge1 : q11EdgeS001G006082E0AtanP6 = N3.frac (1791385035968310119283309391143437019100661473859579029031323309624903037963285614767901480325387386013236090657170538944081) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_3ac8ef98bb4ca174
  have hBridge2 : q11EdgeS001G006082E0AtanP5 = N3.frac (5140327446415538623822903935589788641583152230634399369724798689849604396254468613321720825268906417401) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_6ff77e9ea66c1d5a
  have hBridge3 : q11EdgeS001G006082E0AtanDown = N3.frac (18668055291) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (18668055291 : Int) * (18668055291 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (348496288347833094681 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G006082E0AtanDown * q11EdgeS001G006082E0AtanDown) = N3.frac (348496288347833094681) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G006082E0AtanDown ^ 2) = (q11EdgeS001G006082E0AtanDown * q11EdgeS001G006082E0AtanDown) := pow_two q11EdgeS001G006082E0AtanDown
  have hBridge10 : (q11EdgeS001G006082E0AtanDown ^ 2) = N3.frac (348496288347833094681) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (5140327446415538623822903935589788641583152230634399369724798689849604396254468613321720825268906417401 : Int) * (348496288347833094681 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (1791385035968310119283309391143437019100661473859579029031323309624903037963285614767901480325387386013236090657170538944081 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G006082E0AtanP5 * (q11EdgeS001G006082E0AtanDown ^ 2)) = N3.frac (1791385035968310119283309391143437019100661473859579029031323309624903037963285614767901480325387386013236090657170538944081) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1791385035968310119283309391143437019100661473859579029031323309624903037963285614767901480325387386013236090657170538944081 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (1791385035968310119283309391143437019100661473859579029031323309624903037963285614767901480325387386013236090657170538944081 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G006082E0AtanP5 * (q11EdgeS001G006082E0AtanDown ^ 2)) = q11EdgeS001G006082E0AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G006082E0AtanDown ^ 2) 5 q11EdgeS001G006082E0AtanP5 q11EdgeS001G006082E0AtanP6 q11EdgeS001G006082E0AtanP5_exact hBridge19
def q11EdgeS001G006082E0AtanSeries : QI := ⟨((71182672518940656302555444043640470871286226329720812455692173284717873668883554924186811728429206557245733270742001284020254376952631565702453256029189141 : Rat) / (5005 * 2 ^ 507)), ((71182672520847925797828426918702608407213138122503783621808372550004940458925835115204827401479156706571130164808322096642993893477254669642629281648233451 : Rat) / (5005 * 2 ^ 507))⟩
def q11EdgeS001G006082E0AtanShifted : QI := ⟨((71182672518940656302555444043640470871286226329720812455692173284717873668883554924186811728429206557245733270742001284020254376952631565702453256029189141 : Rat) / (5005 * 2 ^ 507)), ((71182672520847925797828426918702608407213138122503783621808372550004940458925835115204827401479156706571130164808322096642993893477254669642629281648233451 : Rat) / (5005 * 2 ^ 507))⟩
def q11EdgeS001G006082E0AtanPositive : QI := ⟨((61471543544645955272642652726489992246002103506152538599438319789443345585348522608655658650806307049950082918366277614117318154964789899390134100591432841501576523795969 : Rat) / (95462799072265625 * 2 ^ 507)), ((61471543544682333551484783533799620907614674479160906839232031395796575335480418801231181101247541708830840968403750472714281269572067264567229527947901507597852271849983 : Rat) / (95462799072265625 * 2 ^ 507))⟩
def q11EdgeS001G006082E0AtanValue : QI := ⟨((1689787056151 : Rat) / 1099511627776), ((1689787056153 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_3fa13d475af838f8 : q11EdgeS001G006082E0AtanSeries.lo = N3.frac (71182672518940656302555444043640470871286226329720812455692173284717873668883554924186811728429206557245733270742001284020254376952631565702453256029189141) (((5005 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G006082E0AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_98fb60aa61a26df5 : q11EdgeS001G006082E0AtanSeries.hi = N3.frac (71182672520847925797828426918702608407213138122503783621808372550004940458925835115204827401479156706571130164808322096642993893477254669642629281648233451) (((5005 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G006082E0AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G006082E0AtanSeries_exact : atser q11EdgeS001G006082E0AtanRatio = q11EdgeS001G006082E0AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G006082E0AtanRatio q11EdgeS001G006082E0AtanDown q11EdgeS001G006082E0AtanUp q11EdgeS001G006082E0AtanH0 q11EdgeS001G006082E0AtanP6 q11EdgeS001G006082E0AtanSeries
    q11EdgeS001G006082E0AtanDown_exact q11EdgeS001G006082E0AtanUp_exact q11EdgeS001G006082E0AtanH0_exact q11EdgeS001G006082E0AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G006082E0AtanDown = N3.frac (18668055291) (549755813888) := rfl
  have hBridge5 : q11EdgeS001G006082E0AtanUp = N3.frac (37336110583) (1099511627776) := rfl
  have hBridge6 : q11EdgeS001G006082E0AtanH0 = N3.frac (970492529610455140166106953819926319574507520924887413573051907076174396866075070921346186291736116949399192931124365813) (((385 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_a4283a0faff142be
  have hBridge7 : q11EdgeS001G006082E0AtanP6 = N3.frac (1791385035968310119283309391143437019100661473859579029031323309624903037963285614767901480325387386013236090657170538944081) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_3ac8ef98bb4ca174
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt10 : (0 : Int) * 549755813888 ≤ (18668055291 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 18668055291 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS001G006082E0AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (18668055291 : Int) * (970492529610455140166106953819926319574507520924887413573051907076174396866075070921346186291736116949399192931124365813 : Int) * (((385 * 2 ^ 429 : Nat) : Int) : Int) = (18117208202270431248296039538129968191363041994721137694531716868911017789454466546116436917846116087593026382869006015794394166583 : Int) * 549755813888 * ((385 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G006082E0AtanDown * q11EdgeS001G006082E0AtanH0) = N3.frac (18117208202270431248296039538129968191363041994721137694531716868911017789454466546116436917846116087593026382869006015794394166583) (((385 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (18668055291 : Int) * (1791385035968310119283309391143437019100661473859579029031323309624903037963285614767901480325387386013236090657170538944081 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (33441674898926437030615625007325227984347371488684172483940837714974802383212487884512110966755080393089051398224748146624372865182571 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS001G006082E0AtanDown * q11EdgeS001G006082E0AtanP6) = N3.frac (33441674898926437030615625007325227984347371488684172483940837714974802383212487884512110966755080393089051398224748146624372865182571) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (33441674898926437030615625007325227984347371488684172483940837714974802383212487884512110966755080393089051398224748146624372865182571 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (33441674898926437030615625007325227984347371488684172483940837714974802383212487884512110966755080393089051398224748146624372865182571 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS001G006082E0AtanDown * q11EdgeS001G006082E0AtanP6) / (13 : Rat)) = N3.frac (33441674898926437030615625007325227984347371488684172483940837714974802383212487884512110966755080393089051398224748146624372865182571) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((385 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : ((18117208202270431248296039538129968191363041994721137694531716868911017789454466546116436917846116087593026382869006015794394166583 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (33441674898926437030615625007325227984347371488684172483940837714974802383212487884512110966755080393089051398224748146624372865182571 : Int) * ((385 * 2 ^ 429 : Nat) : Int)) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (71182672518940656302555444043640470871286226329720812455692173284717873668883554924186811728429206557245733270742001284020254376952631565702453256029189141 : Int) * ((385 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS001G006082E0AtanDown * q11EdgeS001G006082E0AtanH0) - ((q11EdgeS001G006082E0AtanDown * q11EdgeS001G006082E0AtanP6) / (13 : Rat))) = N3.frac (71182672518940656302555444043640470871286226329720812455692173284717873668883554924186811728429206557245733270742001284020254376952631565702453256029189141) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((385 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt37 : ((18117208202270431248296039538129968191363041994721137694531716868911017789454466546116436917846116087593026382869006015794394166583 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (33441674898926437030615625007325227984347371488684172483940837714974802383212487884512110966755080393089051398224748146624372865182571 : Int) * ((385 * 2 ^ 429 : Nat) : Int)) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (71182672518940656328305533715813827384860257585361238003639649331004686481517999964717409563502822228320058715143413186698823953585687638603220362219768811 : Int) * ((385 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS001G006082E0AtanDown * q11EdgeS001G006082E0AtanH0) + ((q11EdgeS001G006082E0AtanDown * q11EdgeS001G006082E0AtanP6) / (13 : Rat))) = N3.frac (71182672518940656328305533715813827384860257585361238003639649331004686481517999964717409563502822228320058715143413186698823953585687638603220362219768811) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((37336110583 : Int) * 549755813888 - (18668055291 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge43 : (q11EdgeS001G006082E0AtanUp - q11EdgeS001G006082E0AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt47 : ((71182672518940656328305533715813827384860257585361238003639649331004686481517999964717409563502822228320058715143413186698823953585687638603220362219768811 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 507 : Nat) : Int)) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (71182672520847925797828426918702608407213138122503783621808372550004940458925835115204827401479156706571130164808322096642993893477254669642629281648233451 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS001G006082E0AtanDown * q11EdgeS001G006082E0AtanH0) + ((q11EdgeS001G006082E0AtanDown * q11EdgeS001G006082E0AtanP6) / (13 : Rat))) + (q11EdgeS001G006082E0AtanUp - q11EdgeS001G006082E0AtanDown)) = N3.frac (71182672520847925797828426918702608407213138122503783621808372550004940458925835115204827401479156706571130164808322096642993893477254669642629281648233451) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS001G006082E0AtanSeries.lo = N3.frac (71182672518940656302555444043640470871286226329720812455692173284717873668883554924186811728429206557245733270742001284020254376952631565702453256029189141) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_3fa13d475af838f8
  have hBridge52 : q11EdgeS001G006082E0AtanSeries.hi = N3.frac (71182672520847925797828426918702608407213138122503783621808372550004940458925835115204827401479156706571130164808322096642993893477254669642629281648233451) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_98fb60aa61a26df5
  have hInt53 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt54 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (71182672518940656302555444043640470871286226329720812455692173284717873668883554924186811728429206557245733270742001284020254376952631565702453256029189141 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) = (71182672518940656302555444043640470871286226329720812455692173284717873668883554924186811728429206557245733270742001284020254376952631565702453256029189141 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS001G006082E0AtanDown * q11EdgeS001G006082E0AtanH0) - ((q11EdgeS001G006082E0AtanDown * q11EdgeS001G006082E0AtanP6) / (13 : Rat))) = q11EdgeS001G006082E0AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt58 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (71182672520847925797828426918702608407213138122503783621808372550004940458925835115204827401479156706571130164808322096642993893477254669642629281648233451 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) = (71182672520847925797828426918702608407213138122503783621808372550004940458925835115204827401479156706571130164808322096642993893477254669642629281648233451 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS001G006082E0AtanDown * q11EdgeS001G006082E0AtanH0) + ((q11EdgeS001G006082E0AtanDown * q11EdgeS001G006082E0AtanP6) / (13 : Rat))) + (q11EdgeS001G006082E0AtanUp - q11EdgeS001G006082E0AtanDown)) = q11EdgeS001G006082E0AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_0c905fd25563bddc : q11EdgeS001G006082E0AtanShifted.lo = N3.frac (71182672518940656302555444043640470871286226329720812455692173284717873668883554924186811728429206557245733270742001284020254376952631565702453256029189141) (((5005 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G006082E0AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_56c4c75d1d12b471 : q11EdgeS001G006082E0AtanShifted.hi = N3.frac (71182672520847925797828426918702608407213138122503783621808372550004940458925835115204827401479156706571130164808322096642993893477254669642629281648233451) (((5005 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G006082E0AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G006082E0AtanShifted_exact : atanS q11EdgeS001G006082E0AtanReduced = q11EdgeS001G006082E0AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G006082E0AtanReduced q11EdgeS001G006082E0AtanRatio q11EdgeS001G006082E0AtanIndex q11EdgeS001G006082E0AtanSeries q11EdgeS001G006082E0AtanShifted
    q11EdgeS001G006082E0AtanIndex_exact q11EdgeS001G006082E0AtanRatio_exact q11EdgeS001G006082E0AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G006082E0AtanSeries.lo = N3.frac (71182672518940656302555444043640470871286226329720812455692173284717873668883554924186811728429206557245733270742001284020254376952631565702453256029189141) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_3fa13d475af838f8
  have hBridge5 : q11EdgeS001G006082E0AtanSeries.hi = N3.frac (71182672520847925797828426918702608407213138122503783621808372550004940458925835115204827401479156706571130164808322096642993893477254669642629281648233451) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_98fb60aa61a26df5
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt8 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt9 : ((0 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) + (71182672518940656302555444043640470871286226329720812455692173284717873668883554924186811728429206557245733270742001284020254376952631565702453256029189141 : Int) * 1) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (71182672518940656302555444043640470871286226329720812455692173284717873668883554924186811728429206557245733270742001284020254376952631565702453256029189141 : Int) * 1 * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS001G006082E0AtanSeries.lo) = N3.frac (71182672518940656302555444043640470871286226329720812455692173284717873668883554924186811728429206557245733270742001284020254376952631565702453256029189141) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt13 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt14 : ((0 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) + (71182672520847925797828426918702608407213138122503783621808372550004940458925835115204827401479156706571130164808322096642993893477254669642629281648233451 : Int) * 1) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (71182672520847925797828426918702608407213138122503783621808372550004940458925835115204827401479156706571130164808322096642993893477254669642629281648233451 : Int) * 1 * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS001G006082E0AtanSeries.hi) = N3.frac (71182672520847925797828426918702608407213138122503783621808372550004940458925835115204827401479156706571130164808322096642993893477254669642629281648233451) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS001G006082E0AtanShifted.lo = N3.frac (71182672518940656302555444043640470871286226329720812455692173284717873668883554924186811728429206557245733270742001284020254376952631565702453256029189141) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_0c905fd25563bddc
  have hBridge17 : q11EdgeS001G006082E0AtanShifted.hi = N3.frac (71182672520847925797828426918702608407213138122503783621808372550004940458925835115204827401479156706571130164808322096642993893477254669642629281648233451) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_56c4c75d1d12b471
  have hInt18 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt19 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt20 : (71182672518940656302555444043640470871286226329720812455692173284717873668883554924186811728429206557245733270742001284020254376952631565702453256029189141 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) = (71182672518940656302555444043640470871286226329720812455692173284717873668883554924186811728429206557245733270742001284020254376952631565702453256029189141 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS001G006082E0AtanSeries.lo) = q11EdgeS001G006082E0AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt23 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt24 : (71182672520847925797828426918702608407213138122503783621808372550004940458925835115204827401479156706571130164808322096642993893477254669642629281648233451 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) = (71182672520847925797828426918702608407213138122503783621808372550004940458925835115204827401479156706571130164808322096642993893477254669642629281648233451 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS001G006082E0AtanSeries.hi) = q11EdgeS001G006082E0AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS001G006082E0AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_2ecc54db3ac8317c : q11EdgeS001G006082E0AtanPositive.lo = N3.frac (61471543544645955272642652726489992246002103506152538599438319789443345585348522608655658650806307049950082918366277614117318154964789899390134100591432841501576523795969) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G006082E0AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_251d503996a18952 : q11EdgeS001G006082E0AtanPositive.hi = N3.frac (61471543544682333551484783533799620907614674479160906839232031395796575335480418801231181101247541708830840968403750472714281269572067264567229527947901507597852271849983) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G006082E0AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G006082E0AtanPositive_exact : atanP q11EdgeS001G006082E0AtanMagnitude = q11EdgeS001G006082E0AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G006082E0AtanMagnitude q11EdgeS001G006082E0AtanReduced q11EdgeS001G006082E0AtanShifted q11EdgeS001G006082E0AtanPositive
    q11EdgeS001G006082E0AtanReduced_exact q11EdgeS001G006082E0AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G006082E0AtanMagnitude = N3.frac (12031043920330355969761) (408538095350000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (408538095350000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 408538095349999999999 rfl
  have hInt7 : (1 : Int) * 408538095350000000000 < (12031043920330355969761 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11622505824980355969760 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G006082E0AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS001G006082E0AtanShifted.lo = N3.frac (71182672518940656302555444043640470871286226329720812455692173284717873668883554924186811728429206557245733270742001284020254376952631565702453256029189141) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_0c905fd25563bddc
  have hBridge24 : q11EdgeS001G006082E0AtanShifted.hi = N3.frac (71182672520847925797828426918702608407213138122503783621808372550004940458925835115204827401479156706571130164808322096642993893477254669642629281648233451) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_56c4c75d1d12b471
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt33 : ((157079632679489661923 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) - (71182672520847925797828426918702608407213138122503783621808372550004940458925835115204827401479156706571130164808322096642993893477254669642629281648233451 : Int) * 100000000000000000000) * (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) = (61471543544645955272642652726489992246002103506152538599438319789443345585348522608655658650806307049950082918366277614117318154964789899390134100591432841501576523795969 : Int) * 100000000000000000000 * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G006082E0AtanShifted.hi) = N3.frac (61471543544645955272642652726489992246002103506152538599438319789443345585348522608655658650806307049950082918366277614117318154964789899390134100591432841501576523795969) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt42 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt43 : ((314159265358979323847 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) - (71182672518940656302555444043640470871286226329720812455692173284717873668883554924186811728429206557245733270742001284020254376952631565702453256029189141 : Int) * 200000000000000000000) * (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) = (61471543544682333551484783533799620907614674479160906839232031395796575335480418801231181101247541708830840968403750472714281269572067264567229527947901507597852271849983 : Int) * 200000000000000000000 * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G006082E0AtanShifted.lo) = N3.frac (61471543544682333551484783533799620907614674479160906839232031395796575335480418801231181101247541708830840968403750472714281269572067264567229527947901507597852271849983) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G006082E0AtanPositive.lo = N3.frac (61471543544645955272642652726489992246002103506152538599438319789443345585348522608655658650806307049950082918366277614117318154964789899390134100591432841501576523795969) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_2ecc54db3ac8317c
  have hBridge46 : q11EdgeS001G006082E0AtanPositive.hi = N3.frac (61471543544682333551484783533799620907614674479160906839232031395796575335480418801231181101247541708830840968403750472714281269572067264567229527947901507597852271849983) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_251d503996a18952
  have hInt47 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt48 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt49 : (61471543544645955272642652726489992246002103506152538599438319789443345585348522608655658650806307049950082918366277614117318154964789899390134100591432841501576523795969 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) = (61471543544645955272642652726489992246002103506152538599438319789443345585348522608655658650806307049950082918366277614117318154964789899390134100591432841501576523795969 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G006082E0AtanShifted.hi) = q11EdgeS001G006082E0AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt52 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt53 : (61471543544682333551484783533799620907614674479160906839232031395796575335480418801231181101247541708830840968403750472714281269572067264567229527947901507597852271849983 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) = (61471543544682333551484783533799620907614674479160906839232031395796575335480418801231181101247541708830840968403750472714281269572067264567229527947901507597852271849983 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G006082E0AtanShifted.lo) = q11EdgeS001G006082E0AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G006082E0AtanValue_exact : atanI q11EdgeS001G006082E0AtanArgument = q11EdgeS001G006082E0AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G006082E0AtanArgument q11EdgeS001G006082E0AtanMagnitude q11EdgeS001G006082E0AtanPositive q11EdgeS001G006082E0AtanValue
    q11EdgeS001G006082E0AtanMagnitude_exact q11EdgeS001G006082E0AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G006082E0AtanArgument = N3.frac (12031043920330355969761) (408538095350000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (408538095350000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 408538095349999999999 rfl
  have hInt7 : (0 : Int) * 408538095350000000000 ≤ (12031043920330355969761 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12031043920330355969761 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G006082E0AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G006082E0AtanPositive.lo = N3.frac (61471543544645955272642652726489992246002103506152538599438319789443345585348522608655658650806307049950082918366277614117318154964789899390134100591432841501576523795969) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_2ecc54db3ac8317c
  have hBridge10 : q11EdgeS001G006082E0AtanPositive.hi = N3.frac (61471543544682333551484783533799620907614674479160906839232031395796575335480418801231181101247541708830840968403750472714281269572067264567229527947901507597852271849983) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_251d503996a18952
  have hInt11 : 0 < ((95462799072265625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt12 : (1689787056151 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) ≤ (61471543544645955272642652726489992246002103506152538599438319789443345585348522608655658650806307049950082918366277614117318154964789899390134100591432841501576523795969 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 37009279964178199400643299673045692030782702678906351574374807735354228896861353395736303518980609793067125946898218801387264782436910208177689497810611749133473697234944 rfl
  have hInt13 : (61471543544645955272642652726489992246002103506152538599438319789443345585348522608655658650806307049950082918366277614117318154964789899390134100591432841501576523795969 : Int) * 1099511627776 < ((1689787056151 : Int)+1) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 2989059861310545861602829312848189211512935603431390787353398556933734118288539541741154518351300135009504556174139976447531040346674733794745269242188250866526302765055 rfl
  have hBridge14 : (rdn q11EdgeS001G006082E0AtanPositive.lo) = N3.frac (1689787056151) 1099511627776 := root129_rdn_cert (1689787056151 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((95462799072265625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt16 : ((1689787056153 : Int)-1) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) < (61471543544682333551484783533799620907614674479160906839232031395796575335480418801231181101247541708830840968403750472714281269572067264567229527947901507597852271849983 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 37009280724089918611723979654894006385246187401772355962789987245497199277880915756533054698819077746507935997192649695630847721041897110602478393413383023354471207927807 rfl
  have hInt17 : (61471543544682333551484783533799620907614674479160906839232031395796575335480418801231181101247541708830840968403750472714281269572067264567229527947901507597852271849983 : Int) * 1099511627776 ≤ (1689787056153 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 2989059101398826650522149330999874857049450880565386398938219046790763737268977180944403338512832181568694505879709082203948101741687831369956373639416976645528792072192 rfl
  have hBridge18 : (rup q11EdgeS001G006082E0AtanPositive.hi) = N3.frac (1689787056153) 1099511627776 := root129_rup_cert (1689787056153 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G006082E0AtanValue.lo = N3.frac (1689787056151) (1099511627776) := rfl
  have hBridge20 : q11EdgeS001G006082E0AtanValue.hi = N3.frac (1689787056153) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1689787056151 : Int) * 1099511627776 = (1689787056151 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G006082E0AtanPositive.lo) = q11EdgeS001G006082E0AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1689787056153 : Int) * 1099511627776 = (1689787056153 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G006082E0AtanPositive.hi) = q11EdgeS001G006082E0AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G006082E0 : EV := ⟨⟨((-186167297259 : Rat) / 1099511627776), ((-186167296991 : Rat) / 1099511627776)⟩, ⟨((1929326975231 : Rat) / 2199023255552), ((1929326975453 : Rat) / 2199023255552)⟩, ⟨((1689787056151 : Rat) / 1099511627776), ((1689787056153 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS001G006082E0AtU_exact : edge q11EdgeS001G006082E0U q11EdgeS001G006082Y = q11EdgeS001G006082E0 := by
  refine q11Edge082_exact q11EdgeS001G006082E0U q11EdgeS001G006082Y q11EdgeS001G006082E0LogArgument q11EdgeS001G006082E0AtanArgument q11EdgeS001G006082E0LogValue q11EdgeS001G006082E0AtanValue q11EdgeS001G006082E0
    q11EdgeS001G006082E0LogArgument_exact q11EdgeS001G006082E0AtanArgument_exact q11EdgeS001G006082E0LogValue_exact q11EdgeS001G006082E0AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G006082E0U = N3.frac (12031043920330355969761) (5006365377294567445000) := rfl
  have hBridge5 : q11EdgeS001G006082Y = N3.frac (81707619070000000) (1001273075458913489) := rfl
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
  have hInt17 : 0 < (5006365377294567445000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5006365377294567444999 rfl
  have hInt18 : (0 : Int) * 5006365377294567445000 ≤ (12031043920330355969761 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12031043920330355969761 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G006082E0U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1001273075458913489 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1001273075458913488 rfl
  have hInt22 : (0 : Int) * 1001273075458913489 ≤ (81707619070000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 81707619070000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G006082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G006082E0LogValue.lo = N3.frac (1929326975231) (1099511627776) := rfl
  have hBridge25 : q11EdgeS001G006082E0LogValue.hi = N3.frac (1929326975453) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1929326975231 : Int) * (2199023255552 : Int) = (1929326975231 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G006082E0LogValue.lo) = N3.frac (1929326975231) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1929326975453 : Int) * (2199023255552 : Int) = (1929326975453 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G006082E0LogValue.hi) = N3.frac (1929326975453) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G006082E0AtanValue.lo = N3.frac (1689787056151) (1099511627776) := rfl
  have hBridge37 : q11EdgeS001G006082E0AtanValue.hi = N3.frac (1689787056153) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1929326975231 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-269696280321 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G006082E0LogValue.lo) - (1 : Rat)) = N3.frac (-269696280321) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5006365377294567445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (11009113890461116484987534704640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (12031043920330355969761 : Int) * (-269696280321 : Int) * (11009113890461116484987534704640000 : Int) = (-3244727793691678474546378455373281 : Int) * 5006365377294567445000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS001G006082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G006082E0LogValue.lo) - (1 : Rat))) = N3.frac (-3244727793691678474546378455373281) (11009113890461116484987534704640000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1001273075458913489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (8600870226922747253896511488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (81707619070000000 : Int) * (1689787056151 : Int) * (8600870226922747253896511488 : Int) = (1078659977292207878121640625 : Int) * 1001273075458913489 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS001G006082Y * q11EdgeS001G006082E0AtanValue.lo) = N3.frac (1078659977292207878121640625) (8600870226922747253896511488) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (11009113890461116484987534704640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (8600870226922747253896511488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (11009113890461116484987534704640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-3244727793691678474546378455373281 : Int) * 8600870226922747253896511488 + (1078659977292207878121640625 : Int) * 11009113890461116484987534704640000) * (11009113890461116484987534704640000 : Int) = (-1864043022757652390550678455373281 : Int) * 11009113890461116484987534704640000 * 8600870226922747253896511488 := rfl
  have hBridge57 : ((q11EdgeS001G006082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G006082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS001G006082Y * q11EdgeS001G006082E0AtanValue.lo)) = N3.frac (-1864043022757652390550678455373281) (11009113890461116484987534704640000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1929326975453 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-269696280099 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G006082E0LogValue.hi) - (1 : Rat)) = N3.frac (-269696280099) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5006365377294567445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (11009113890461116484987534704640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (12031043920330355969761 : Int) * (-269696280099 : Int) * (11009113890461116484987534704640000 : Int) = (-3244727791020786724233039430086339 : Int) * 5006365377294567445000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS001G006082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G006082E0LogValue.hi) - (1 : Rat))) = N3.frac (-3244727791020786724233039430086339) (11009113890461116484987534704640000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1001273075458913489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (8600870226922747253896511488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (81707619070000000 : Int) * (1689787056153 : Int) * (8600870226922747253896511488 : Int) = (1078659977293484559669609375 : Int) * 1001273075458913489 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS001G006082Y * q11EdgeS001G006082E0AtanValue.hi) = N3.frac (1078659977293484559669609375) (8600870226922747253896511488) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (11009113890461116484987534704640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (8600870226922747253896511488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (11009113890461116484987534704640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-3244727791020786724233039430086339 : Int) * 8600870226922747253896511488 + (1078659977293484559669609375 : Int) * 11009113890461116484987534704640000) * (11009113890461116484987534704640000 : Int) = (-1864043020085126487855939430086339 : Int) * 11009113890461116484987534704640000 * 8600870226922747253896511488 := rfl
  have hBridge77 : ((q11EdgeS001G006082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G006082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS001G006082Y * q11EdgeS001G006082E0AtanValue.hi)) = N3.frac (-1864043020085126487855939430086339) (11009113890461116484987534704640000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (11009113890461116484987534704640000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-186167297259 : Int) * 11009113890461116484987534704640000 ≤ (-1864043022757652390550678455373281 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6898844946945434779644080573906944 rfl
  have hInt80 : (-1864043022757652390550678455373281 : Int) * 1099511627776 < ((-186167297259 : Int)+1) * 11009113890461116484987534704640000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4110268943515681705343454130733055 rfl
  have hBridge81 : (rdn ((q11EdgeS001G006082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G006082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS001G006082Y * q11EdgeS001G006082E0AtanValue.lo))) = N3.frac (-186167297259) 1099511627776 := root129_rdn_cert (-186167297259 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (11009113890461116484987534704640000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-186167296991 : Int)-1) * 11009113890461116484987534704640000 < (-1864043020085126487855939430086339 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5938741739243623812729538332327935 rfl
  have hInt84 : (-1864043020085126487855939430086339 : Int) * 1099511627776 ≤ (-186167296991 : Int) * 11009113890461116484987534704640000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5070372151217492672257996372312064 rfl
  have hBridge85 : (rup ((q11EdgeS001G006082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G006082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS001G006082Y * q11EdgeS001G006082E0AtanValue.hi))) = N3.frac (-186167296991) 1099511627776 := root129_rup_cert (-186167296991 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G006082E0.g.lo = N3.frac (-186167297259) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-186167297259 : Int) * 1099511627776 = (-186167297259 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G006082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G006082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS001G006082Y * q11EdgeS001G006082E0AtanValue.lo))) = q11EdgeS001G006082E0.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G006082E0.g.hi = N3.frac (-186167296991) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-186167296991 : Int) * 1099511627776 = (-186167296991 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G006082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G006082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS001G006082Y * q11EdgeS001G006082E0AtanValue.hi))) = q11EdgeS001G006082E0.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G006082E0.l.lo = N3.frac (1929326975231) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1929326975231 : Int) * 2199023255552 = (1929326975231 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G006082E0LogValue.lo) = q11EdgeS001G006082E0.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G006082E0.l.hi = N3.frac (1929326975453) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1929326975453 : Int) * 2199023255552 = (1929326975453 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G006082E0LogValue.hi) = q11EdgeS001G006082E0.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G006082E0.a.lo = N3.frac (1689787056151) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1689787056151 : Int) * 1099511627776 = (1689787056151 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS001G006082E0AtanValue.lo = q11EdgeS001G006082E0.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G006082E0.a.hi = N3.frac (1689787056153) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1689787056153 : Int) * 1099511627776 = (1689787056153 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS001G006082E0AtanValue.hi = q11EdgeS001G006082E0.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G006082E0_exact : edge (q11EdgeS001G006082X) q11EdgeS001G006082Y = q11EdgeS001G006082E0 := by
  rw [q11EdgeS001G006082E0U_exact]
  exact q11EdgeS001G006082E0AtU_exact

end Li2Lean.P0.Q11Data
end
