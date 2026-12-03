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
def q11EdgeS002G027082F03U : Rat := ((29646381842121316531989 : Rat) / 5034145872028573805000)
def q11EdgeS002G027082F03LogArgument : Rat := ((879803278166385724880203421188409838060296121 : Rat) / 25342624660862329788976982382332178025000000)
def q11EdgeS002G027082F03AtanArgument : Rat := ((9882127280707105510663 : Rat) / 315404825850000000000)
theorem q11EdgeS002G027082F03U_exact : q11EdgeS002G027082X + frequencyEdge 3 = q11EdgeS002G027082F03U := by
  have hBridge1 : q11EdgeS002G027082X = N3.frac (12026871290021308214489) (5034145872028573805000) := rfl
  have hBridge2 : frequencyEdge 3 = N3.frac (7) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5034145872028573805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5034145872028573805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12026871290021308214489 : Int) * 2 + (7 : Int) * 5034145872028573805000) * (5034145872028573805000 : Int) = (29646381842121316531989 : Int) * 5034145872028573805000 * 2 := rfl
  have hBridge7 : (q11EdgeS002G027082X + frequencyEdge 3) = N3.frac (29646381842121316531989) (5034145872028573805000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS002G027082F03U = N3.frac (29646381842121316531989) (5034145872028573805000) := rfl
  have hInt9 : (5034145872028573805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5034145872028573805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (29646381842121316531989 : Int) * 5034145872028573805000 = (29646381842121316531989 : Int) * 5034145872028573805000 := rfl
  have hBridge12 : (q11EdgeS002G027082X + frequencyEdge 3) = q11EdgeS002G027082F03U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS002G027082F03LogArgument_exact : q11EdgeS002G027082F03U ^ 2 + q11EdgeS002G027082Y ^ 2 = q11EdgeS002G027082F03LogArgument := by
  have hBridge1 : q11EdgeS002G027082F03U = N3.frac (29646381842121316531989) (5034145872028573805000) := rfl
  have hInt2 : (5034145872028573805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5034145872028573805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25342624660862329788976982382332178025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (29646381842121316531989 : Int) * (29646381842121316531989 : Int) * (25342624660862329788976982382332178025000000 : Int) = (878907956328860505426200921188409838060296121 : Int) * 5034145872028573805000 * 5034145872028573805000 := rfl
  have hBridge6 : (q11EdgeS002G027082F03U * q11EdgeS002G027082F03U) = N3.frac (878907956328860505426200921188409838060296121) (25342624660862329788976982382332178025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G027082F03U ^ 2) = (q11EdgeS002G027082F03U * q11EdgeS002G027082F03U) := pow_two q11EdgeS002G027082F03U
  have hBridge8 : (q11EdgeS002G027082F03U ^ 2) = N3.frac (878907956328860505426200921188409838060296121) (25342624660862329788976982382332178025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((878907956328860505426200921188409838060296121 : Int) * 1013704986434493191559079295293287121 + (35812873501008778160100000000000000 : Int) * 25342624660862329788976982382332178025000000) * (25342624660862329788976982382332178025000000 : Int) = (879803278166385724880203421188409838060296121 : Int) * 25342624660862329788976982382332178025000000 * 1013704986434493191559079295293287121 := rfl
  have hBridge21 : ((q11EdgeS002G027082F03U ^ 2) + (q11EdgeS002G027082Y ^ 2)) = N3.frac (879803278166385724880203421188409838060296121) (25342624660862329788976982382332178025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G027082F03LogArgument = N3.frac (879803278166385724880203421188409838060296121) (25342624660862329788976982382332178025000000) := rfl
  have hInt23 : (25342624660862329788976982382332178025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25342624660862329788976982382332178025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (879803278166385724880203421188409838060296121 : Int) * 25342624660862329788976982382332178025000000 = (879803278166385724880203421188409838060296121 : Int) * 25342624660862329788976982382332178025000000 := rfl
  have hBridge26 : ((q11EdgeS002G027082F03U ^ 2) + (q11EdgeS002G027082Y ^ 2)) = q11EdgeS002G027082F03LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G027082F03AtanArgument_exact : q11EdgeS002G027082F03U / q11EdgeS002G027082Y = q11EdgeS002G027082F03AtanArgument := by
  have hBridge1 : q11EdgeS002G027082F03U = N3.frac (29646381842121316531989) (5034145872028573805000) := rfl
  have hBridge2 : q11EdgeS002G027082Y = N3.frac (189242895510000000) (1006829174405714761) := rfl
  have hInt3 : (5034145872028573805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1006829174405714761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (315404825850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (189242895510000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (29646381842121316531989 : Int) * 1006829174405714761 * (315404825850000000000 : Int) = (9882127280707105510663 : Int) * 5034145872028573805000 * (189242895510000000 : Int) := rfl
  have hBridge8 : (q11EdgeS002G027082F03U / q11EdgeS002G027082Y) = N3.frac (9882127280707105510663) (315404825850000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G027082F03AtanArgument = N3.frac (9882127280707105510663) (315404825850000000000) := rfl
  have hInt10 : (315404825850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (315404825850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (9882127280707105510663 : Int) * 315404825850000000000 = (9882127280707105510663 : Int) * 315404825850000000000 := rfl
  have hBridge13 : (q11EdgeS002G027082F03U / q11EdgeS002G027082Y) = q11EdgeS002G027082F03AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G027082F03LogK : Int := 5
def q11EdgeS002G027082F03LogDown : Rat := ((1192844500427 : Rat) / 1099511627776)
def q11EdgeS002G027082F03LogUp : Rat := ((298211125107 : Rat) / 274877906944)
def q11EdgeS002G027082F03LogY : Rat := ((93332872651 : Rat) / 2292356128203)
theorem q11EdgeS002G027082F03LogK_exact : logRed q11EdgeS002G027082F03LogArgument = q11EdgeS002G027082F03LogK := by
  have hBridge1 : q11EdgeS002G027082F03LogArgument = N3.frac (879803278166385724880203421188409838060296121) (25342624660862329788976982382332178025000000) := rfl
  have hInt2 : (25342624660862329788976982382332178025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (3672702557599195075273062417577308882990281 : Int) * 879803278166385724880203421188409838060296121 + (-127502805772758165732397366869130956389542433 : Int) * 25342624660862329788976982382332178025000000 = 1 := rfl
  have hBridge4 : q11EdgeS002G027082F03LogArgument.num = (879803278166385724880203421188409838060296121 : Int) ∧ q11EdgeS002G027082F03LogArgument.den = (25342624660862329788976982382332178025000000 : Nat) := N3.canonical hInt2 (3672702557599195075273062417577308882990281) (-127502805772758165732397366869130956389542433) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 149 ≤ 879803278166385724880203421188409838060296121 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (879803278166385724880203421188409838060296121 : Nat) < 2 ^ (149 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 879803278166385724880203421188409838060296121 = 149 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 25342624660862329788976982382332178025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (25342624660862329788976982382332178025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 25342624660862329788976982382332178025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt12 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt13 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge14 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (5 : Int) = (32 : Rat) := hBridge14
  have hBridge16 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge15.trans hBridge11
  have hInt17 : (25342624660862329788976982382332178025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (810963989147594553247263436234629696800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (879803278166385724880203421188409838060296121 : Int) * 1 * (810963989147594553247263436234629696800000000 : Int) = (879803278166385724880203421188409838060296121 : Int) * 25342624660862329788976982382332178025000000 * (32 : Int) := rfl
  have hBridge22 : (q11EdgeS002G027082F03LogArgument / pow2z (5 : Int)) = N3.frac (879803278166385724880203421188409838060296121) (810963989147594553247263436234629696800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (810963989147594553247263436234629696800000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 810963989147594553247263436234629696799999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (879803278166385724880203421188409838060296121 : Int) * 3 ≤ (4 : Int) * 810963989147594553247263436234629696800000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 604446122091221038348443481373289273019111637 rfl
  have hBridge42 : (q11EdgeS002G027082F03LogArgument / pow2z (5 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (810963989147594553247263436234629696800000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 810963989147594553247263436234629696799999999 rfl
  have hInt45 : (2 : Int) * 810963989147594553247263436234629696800000000 ≤ (879803278166385724880203421188409838060296121 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1017481856203968068146083391095970120580888363 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS002G027082F03LogArgument / pow2z (5 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (149 : Int) - 144 = 5 := rfl
  have he : (Nat.log2 q11EdgeS002G027082F03LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G027082F03LogArgument.den : Int) = 5 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 879803278166385724880203421188409838060296121 : Int) - (Nat.log2 25342624660862329788976982382332178025000000 : Int)) = 5
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS002G027082F03LogArgument (5) he hBridge42 hBridge46
theorem q11EdgeS002G027082F03LogDown_exact : rdn (q11EdgeS002G027082F03LogArgument / pow2z q11EdgeS002G027082F03LogK) = q11EdgeS002G027082F03LogDown := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G027082F03LogK = pow2z (5 : Int) := by simp only [q11EdgeS002G027082F03LogK]
  have hBridge8 : pow2z q11EdgeS002G027082F03LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G027082F03LogArgument = N3.frac (879803278166385724880203421188409838060296121) (25342624660862329788976982382332178025000000) := rfl
  have hInt10 : (25342624660862329788976982382332178025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (810963989147594553247263436234629696800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (879803278166385724880203421188409838060296121 : Int) * 1 * (810963989147594553247263436234629696800000000 : Int) = (879803278166385724880203421188409838060296121 : Int) * 25342624660862329788976982382332178025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS002G027082F03LogArgument / pow2z q11EdgeS002G027082F03LogK) = N3.frac (879803278166385724880203421188409838060296121) (810963989147594553247263436234629696800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (810963989147594553247263436234629696800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1192844500427 : Int) * 810963989147594553247263436234629696800000000 ≤ (879803278166385724880203421188409838060296121 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 334214492743962028712398793954265903688656896 rfl
  have hInt18 : (879803278166385724880203421188409838060296121 : Int) * 1099511627776 < ((1192844500427 : Int)+1) * 810963989147594553247263436234629696800000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 476749496403632524534864642280363793111343103 rfl
  have hBridge19 : (rdn (q11EdgeS002G027082F03LogArgument / pow2z q11EdgeS002G027082F03LogK)) = N3.frac (1192844500427) 1099511627776 := root129_rdn_cert (1192844500427 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G027082F03LogDown = N3.frac (1192844500427) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1192844500427 : Int) * 1099511627776 = (1192844500427 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS002G027082F03LogArgument / pow2z q11EdgeS002G027082F03LogK)) = q11EdgeS002G027082F03LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G027082F03LogUp_exact : rup (q11EdgeS002G027082F03LogArgument / pow2z q11EdgeS002G027082F03LogK) = q11EdgeS002G027082F03LogUp := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G027082F03LogK = pow2z (5 : Int) := by simp only [q11EdgeS002G027082F03LogK]
  have hBridge8 : pow2z q11EdgeS002G027082F03LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G027082F03LogArgument = N3.frac (879803278166385724880203421188409838060296121) (25342624660862329788976982382332178025000000) := rfl
  have hInt10 : (25342624660862329788976982382332178025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (810963989147594553247263436234629696800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (879803278166385724880203421188409838060296121 : Int) * 1 * (810963989147594553247263436234629696800000000 : Int) = (879803278166385724880203421188409838060296121 : Int) * 25342624660862329788976982382332178025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS002G027082F03LogArgument / pow2z q11EdgeS002G027082F03LogK) = N3.frac (879803278166385724880203421188409838060296121) (810963989147594553247263436234629696800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (810963989147594553247263436234629696800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1192844500428 : Int)-1) * 810963989147594553247263436234629696800000000 < (879803278166385724880203421188409838060296121 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 334214492743962028712398793954265903688656895 rfl
  have hInt18 : (879803278166385724880203421188409838060296121 : Int) * 1099511627776 ≤ (1192844500428 : Int) * 810963989147594553247263436234629696800000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 476749496403632524534864642280363793111343104 rfl
  have hBridge19 : (rup (q11EdgeS002G027082F03LogArgument / pow2z q11EdgeS002G027082F03LogK)) = N3.frac (1192844500428) 1099511627776 := root129_rup_cert (1192844500428 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G027082F03LogUp = N3.frac (298211125107) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1192844500428 : Int) * 274877906944 = (298211125107 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS002G027082F03LogArgument / pow2z q11EdgeS002G027082F03LogK)) = q11EdgeS002G027082F03LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G027082F03LogY_exact : logCoordinate q11EdgeS002G027082F03LogDown = q11EdgeS002G027082F03LogY := by
  have hBridge1 : q11EdgeS002G027082F03LogDown = N3.frac (1192844500427) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1192844500427 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (93332872651 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS002G027082F03LogDown - (1 : Rat)) = N3.frac (93332872651) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1192844500427 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2292356128203 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS002G027082F03LogDown + (1 : Rat)) = N3.frac (2292356128203) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2292356128203 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2292356128203 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (93332872651 : Int) * 1099511627776 * (2292356128203 : Int) = (93332872651 : Int) * 1099511627776 * (2292356128203 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G027082F03LogDown - (1 : Rat)) / (q11EdgeS002G027082F03LogDown + (1 : Rat))) = N3.frac (93332872651) (2292356128203) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G027082F03LogDown = ((q11EdgeS002G027082F03LogDown - (1 : Rat)) / (q11EdgeS002G027082F03LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G027082F03LogDown = N3.frac (93332872651) (2292356128203) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G027082F03LogY = N3.frac (93332872651) (2292356128203) := rfl
  have hInt23 : (2292356128203 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2292356128203 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (93332872651 : Int) * 2292356128203 = (93332872651 : Int) * 2292356128203 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G027082F03LogDown = q11EdgeS002G027082F03LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G027082F03LogH0 : Rat := ((1543553761161943198662992603076056822472868687746850737136327783320091989681778319331990598506185258037882780307198234704877868 : Rat) / 1542700469109746273637194914089094599208895209716908078425324337620687782406646325365641740657923254809056931046470650974043865)
def q11EdgeS002G027082F03LogH1 : Rat := ((97955411757853050893173731544149641229742279069472817692559064135446764182870474893139703481088850603 : Rat) / 293573895188677511098945927353539021928746242326104046805351533263286422832287479089892351592521397985)
def q11EdgeS002G027082F03LogH2 : Rat := ((11186593270998127184564739313077865010569310116167918214402850191355265082208 : Rat) / 55866730880031542380810870867342714375132151024257493429684159620147033786665)
def q11EdgeS002G027082F03LogH3 : Rat := ((304145489502233235907726949242707936133414857859975 : Rat) / 2126273262284420880528119072017026181042211322037437)
def q11EdgeS002G027082F03LogH4 : Rat := ((6431362447740436527334612 : Rat) / 57803862803608338692101299)
def q11EdgeS002G027082F03LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G027082F03LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G027082F03LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G027082F03LogP1 : Rat := ((8711025117287783767801 : Rat) / 5254896618509848972009209)
def q11EdgeS002G027082F03LogP2 : Rat := ((75881958594018646948241633212443739884375601 : Rat) / 27613938471226245201663884052169171182366380805681)
def q11EdgeS002G027082F03LogP3 : Rat := ((661009647261488035484794424619515782519861455115631507546053823401 : Rat) / 145108391896185824365742521733357699675667924738331151765413401610771516329)
def q11EdgeS002G027082F03LogP4 : Rat := ((5758071640064360390744752492775860877069344814602184825219936771253106495744481644111201 : Rat) / 762529597892668859997262148970231225788951278769101420273640346138406293070876569064655458681873761)
def q11EdgeS002G027082F03LogP5 : Rat := ((50158706683743106412163278439904554632288936307317744909067802815466074301240238867569381752131521587607239001 : Rat) / 4007014205479860451005701075556089868075052492771189814091751526287500733523756689261407118592008454049498522198625067465049)
def q11EdgeS002G027082F03LogP6 : Rat := ((436933753772756837129430865672325581609216025257159064986094919659566407724303287804777655411561514984486919214113768664850495206801 : Rat) / 21056445398697047824592017492125636211456537763218271965787325553522006216621592414296560065263342281051144084765112655783937825655695016825913636241)
theorem q11EdgeS002G027082F03LogH6_exact : hsum (q11EdgeS002G027082F03LogY ^ 2) 6 0 = q11EdgeS002G027082F03LogH6 := by
  have hBridge1 : q11EdgeS002G027082F03LogY = N3.frac (93332872651) (2292356128203) := rfl
  have hInt2 : (2292356128203 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2292356128203 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5254896618509848972009209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (93332872651 : Int) * (93332872651 : Int) * (5254896618509848972009209 : Int) = (8711025117287783767801 : Int) * 2292356128203 * 2292356128203 := rfl
  have hBridge6 : (q11EdgeS002G027082F03LogY * q11EdgeS002G027082F03LogY) = N3.frac (8711025117287783767801) (5254896618509848972009209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G027082F03LogY ^ 2) = (q11EdgeS002G027082F03LogY * q11EdgeS002G027082F03LogY) := pow_two q11EdgeS002G027082F03LogY
  have hBridge8 : (q11EdgeS002G027082F03LogY ^ 2) = N3.frac (8711025117287783767801) (5254896618509848972009209) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G027082F03LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G027082F03LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G027082F03LogH5_exact : hsum (q11EdgeS002G027082F03LogY ^ 2) 5 1 = q11EdgeS002G027082F03LogH5 := by
  have hBridge1 : q11EdgeS002G027082F03LogY = N3.frac (93332872651) (2292356128203) := rfl
  have hInt2 : (2292356128203 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2292356128203 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5254896618509848972009209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (93332872651 : Int) * (93332872651 : Int) * (5254896618509848972009209 : Int) = (8711025117287783767801 : Int) * 2292356128203 * 2292356128203 := rfl
  have hBridge6 : (q11EdgeS002G027082F03LogY * q11EdgeS002G027082F03LogY) = N3.frac (8711025117287783767801) (5254896618509848972009209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G027082F03LogY ^ 2) = (q11EdgeS002G027082F03LogY * q11EdgeS002G027082F03LogY) := pow_two q11EdgeS002G027082F03LogY
  have hBridge8 : (q11EdgeS002G027082F03LogY ^ 2) = N3.frac (8711025117287783767801) (5254896618509848972009209) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G027082F03LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G027082F03LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (5254896618509848972009209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (8711025117287783767801 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 5254896618509848972009209 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G027082F03LogY ^ 2) * q11EdgeS002G027082F03LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G027082F03LogY ^ 2) * q11EdgeS002G027082F03LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G027082F03LogY ^ 2) * q11EdgeS002G027082F03LogH6)) = q11EdgeS002G027082F03LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G027082F03LogY ^ 2) 5 0 q11EdgeS002G027082F03LogH6 q11EdgeS002G027082F03LogH5 q11EdgeS002G027082F03LogH6_exact hBridge32
theorem q11EdgeS002G027082F03LogH4_exact : hsum (q11EdgeS002G027082F03LogY ^ 2) 4 2 = q11EdgeS002G027082F03LogH4 := by
  have hBridge1 : q11EdgeS002G027082F03LogY = N3.frac (93332872651) (2292356128203) := rfl
  have hInt2 : (2292356128203 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2292356128203 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5254896618509848972009209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (93332872651 : Int) * (93332872651 : Int) * (5254896618509848972009209 : Int) = (8711025117287783767801 : Int) * 2292356128203 * 2292356128203 := rfl
  have hBridge6 : (q11EdgeS002G027082F03LogY * q11EdgeS002G027082F03LogY) = N3.frac (8711025117287783767801) (5254896618509848972009209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G027082F03LogY ^ 2) = (q11EdgeS002G027082F03LogY * q11EdgeS002G027082F03LogY) := pow_two q11EdgeS002G027082F03LogY
  have hBridge8 : (q11EdgeS002G027082F03LogY ^ 2) = N3.frac (8711025117287783767801) (5254896618509848972009209) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G027082F03LogH4 = N3.frac (6431362447740436527334612) (57803862803608338692101299) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G027082F03LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (5254896618509848972009209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (57803862803608338692101299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (8711025117287783767801 : Int) * (1 : Int) * (57803862803608338692101299 : Int) = (8711025117287783767801 : Int) * 5254896618509848972009209 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G027082F03LogY ^ 2) * q11EdgeS002G027082F03LogH5) = N3.frac (8711025117287783767801) (57803862803608338692101299) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (57803862803608338692101299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (57803862803608338692101299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 57803862803608338692101299 + (8711025117287783767801 : Int) * 9) * (57803862803608338692101299 : Int) = (6431362447740436527334612 : Int) * 9 * 57803862803608338692101299 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G027082F03LogY ^ 2) * q11EdgeS002G027082F03LogH5)) = N3.frac (6431362447740436527334612) (57803862803608338692101299) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (57803862803608338692101299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (57803862803608338692101299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (6431362447740436527334612 : Int) * 57803862803608338692101299 = (6431362447740436527334612 : Int) * 57803862803608338692101299 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G027082F03LogY ^ 2) * q11EdgeS002G027082F03LogH5)) = q11EdgeS002G027082F03LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G027082F03LogY ^ 2) 4 1 q11EdgeS002G027082F03LogH5 q11EdgeS002G027082F03LogH4 q11EdgeS002G027082F03LogH5_exact hBridge32
theorem q11EdgeS002G027082F03LogH3_exact : hsum (q11EdgeS002G027082F03LogY ^ 2) 3 3 = q11EdgeS002G027082F03LogH3 := by
  have hBridge1 : q11EdgeS002G027082F03LogY = N3.frac (93332872651) (2292356128203) := rfl
  have hInt2 : (2292356128203 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2292356128203 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5254896618509848972009209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (93332872651 : Int) * (93332872651 : Int) * (5254896618509848972009209 : Int) = (8711025117287783767801 : Int) * 2292356128203 * 2292356128203 := rfl
  have hBridge6 : (q11EdgeS002G027082F03LogY * q11EdgeS002G027082F03LogY) = N3.frac (8711025117287783767801) (5254896618509848972009209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G027082F03LogY ^ 2) = (q11EdgeS002G027082F03LogY * q11EdgeS002G027082F03LogY) := pow_two q11EdgeS002G027082F03LogY
  have hBridge8 : (q11EdgeS002G027082F03LogY ^ 2) = N3.frac (8711025117287783767801) (5254896618509848972009209) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G027082F03LogH3 = N3.frac (304145489502233235907726949242707936133414857859975) (2126273262284420880528119072017026181042211322037437) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G027082F03LogH4 = N3.frac (6431362447740436527334612) (57803862803608338692101299) := rfl
  have hInt19 : (5254896618509848972009209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (57803862803608338692101299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (303753323183488697218302724573860883006030188862491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (8711025117287783767801 : Int) * (6431362447740436527334612 : Int) * (303753323183488697218302724573860883006030188862491 : Int) = (56023759820648384203460666978150446769238428212 : Int) * 5254896618509848972009209 * 57803862803608338692101299 := rfl
  have hBridge23 : ((q11EdgeS002G027082F03LogY ^ 2) * q11EdgeS002G027082F03LogH4) = N3.frac (56023759820648384203460666978150446769238428212) (303753323183488697218302724573860883006030188862491) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (303753323183488697218302724573860883006030188862491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2126273262284420880528119072017026181042211322037437 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 303753323183488697218302724573860883006030188862491 + (56023759820648384203460666978150446769238428212 : Int) * 7) * (2126273262284420880528119072017026181042211322037437 : Int) = (304145489502233235907726949242707936133414857859975 : Int) * 7 * 303753323183488697218302724573860883006030188862491 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G027082F03LogY ^ 2) * q11EdgeS002G027082F03LogH4)) = N3.frac (304145489502233235907726949242707936133414857859975) (2126273262284420880528119072017026181042211322037437) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2126273262284420880528119072017026181042211322037437 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2126273262284420880528119072017026181042211322037437 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (304145489502233235907726949242707936133414857859975 : Int) * 2126273262284420880528119072017026181042211322037437 = (304145489502233235907726949242707936133414857859975 : Int) * 2126273262284420880528119072017026181042211322037437 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G027082F03LogY ^ 2) * q11EdgeS002G027082F03LogH4)) = q11EdgeS002G027082F03LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G027082F03LogY ^ 2) 3 2 q11EdgeS002G027082F03LogH4 q11EdgeS002G027082F03LogH3 q11EdgeS002G027082F03LogH4_exact hBridge32
theorem q11EdgeS002G027082F03LogH2_exact : hsum (q11EdgeS002G027082F03LogY ^ 2) 2 4 = q11EdgeS002G027082F03LogH2 := by
  have hBridge1 : q11EdgeS002G027082F03LogY = N3.frac (93332872651) (2292356128203) := rfl
  have hInt2 : (2292356128203 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2292356128203 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5254896618509848972009209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (93332872651 : Int) * (93332872651 : Int) * (5254896618509848972009209 : Int) = (8711025117287783767801 : Int) * 2292356128203 * 2292356128203 := rfl
  have hBridge6 : (q11EdgeS002G027082F03LogY * q11EdgeS002G027082F03LogY) = N3.frac (8711025117287783767801) (5254896618509848972009209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G027082F03LogY ^ 2) = (q11EdgeS002G027082F03LogY * q11EdgeS002G027082F03LogY) := pow_two q11EdgeS002G027082F03LogY
  have hBridge8 : (q11EdgeS002G027082F03LogY ^ 2) = N3.frac (8711025117287783767801) (5254896618509848972009209) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G027082F03LogH2 = N3.frac (11186593270998127184564739313077865010569310116167918214402850191355265082208) (55866730880031542380810870867342714375132151024257493429684159620147033786665) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G027082F03LogH3 = N3.frac (304145489502233235907726949242707936133414857859975) (2126273262284420880528119072017026181042211322037437) := rfl
  have hInt19 : (5254896618509848972009209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2126273262284420880528119072017026181042211322037437 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (11173346176006308476162174173468542875026430204851498685936831924029406757333 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (8711025117287783767801 : Int) * (304145489502233235907726949242707936133414857859975 : Int) * (11173346176006308476162174173468542875026430204851498685936831924029406757333 : Int) = (2649418998363741680513027921864427108575982263283905693203653465171664975 : Int) * 5254896618509848972009209 * 2126273262284420880528119072017026181042211322037437 := rfl
  have hBridge23 : ((q11EdgeS002G027082F03LogY ^ 2) * q11EdgeS002G027082F03LogH3) = N3.frac (2649418998363741680513027921864427108575982263283905693203653465171664975) (11173346176006308476162174173468542875026430204851498685936831924029406757333) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (11173346176006308476162174173468542875026430204851498685936831924029406757333 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (55866730880031542380810870867342714375132151024257493429684159620147033786665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 11173346176006308476162174173468542875026430204851498685936831924029406757333 + (2649418998363741680513027921864427108575982263283905693203653465171664975 : Int) * 5) * (55866730880031542380810870867342714375132151024257493429684159620147033786665 : Int) = (11186593270998127184564739313077865010569310116167918214402850191355265082208 : Int) * 5 * 11173346176006308476162174173468542875026430204851498685936831924029406757333 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G027082F03LogY ^ 2) * q11EdgeS002G027082F03LogH3)) = N3.frac (11186593270998127184564739313077865010569310116167918214402850191355265082208) (55866730880031542380810870867342714375132151024257493429684159620147033786665) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (55866730880031542380810870867342714375132151024257493429684159620147033786665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (55866730880031542380810870867342714375132151024257493429684159620147033786665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11186593270998127184564739313077865010569310116167918214402850191355265082208 : Int) * 55866730880031542380810870867342714375132151024257493429684159620147033786665 = (11186593270998127184564739313077865010569310116167918214402850191355265082208 : Int) * 55866730880031542380810870867342714375132151024257493429684159620147033786665 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G027082F03LogY ^ 2) * q11EdgeS002G027082F03LogH3)) = q11EdgeS002G027082F03LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G027082F03LogY ^ 2) 2 3 q11EdgeS002G027082F03LogH3 q11EdgeS002G027082F03LogH2 q11EdgeS002G027082F03LogH3_exact hBridge32
theorem q11EdgeS002G027082F03LogH1_exact : hsum (q11EdgeS002G027082F03LogY ^ 2) 1 5 = q11EdgeS002G027082F03LogH1 := by
  have hBridge1 : q11EdgeS002G027082F03LogY = N3.frac (93332872651) (2292356128203) := rfl
  have hInt2 : (2292356128203 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2292356128203 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5254896618509848972009209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (93332872651 : Int) * (93332872651 : Int) * (5254896618509848972009209 : Int) = (8711025117287783767801 : Int) * 2292356128203 * 2292356128203 := rfl
  have hBridge6 : (q11EdgeS002G027082F03LogY * q11EdgeS002G027082F03LogY) = N3.frac (8711025117287783767801) (5254896618509848972009209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G027082F03LogY ^ 2) = (q11EdgeS002G027082F03LogY * q11EdgeS002G027082F03LogY) := pow_two q11EdgeS002G027082F03LogY
  have hBridge8 : (q11EdgeS002G027082F03LogY ^ 2) = N3.frac (8711025117287783767801) (5254896618509848972009209) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G027082F03LogH1 = N3.frac (97955411757853050893173731544149641229742279069472817692559064135446764182870474893139703481088850603) (293573895188677511098945927353539021928746242326104046805351533263286422832287479089892351592521397985) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G027082F03LogH2 = N3.frac (11186593270998127184564739313077865010569310116167918214402850191355265082208) (55866730880031542380810870867342714375132151024257493429684159620147033786665) := rfl
  have hInt19 : (5254896618509848972009209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (55866730880031542380810870867342714375132151024257493429684159620147033786665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (293573895188677511098945927353539021928746242326104046805351533263286422832287479089892351592521397985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (8711025117287783767801 : Int) * (11186593270998127184564739313077865010569310116167918214402850191355265082208 : Int) * (293573895188677511098945927353539021928746242326104046805351533263286422832287479089892351592521397985 : Int) = (97446694960547193525089092969967253493531627438135424108553047684623238774648529842252950248384608 : Int) * 5254896618509848972009209 * 55866730880031542380810870867342714375132151024257493429684159620147033786665 := rfl
  have hBridge23 : ((q11EdgeS002G027082F03LogY ^ 2) * q11EdgeS002G027082F03LogH2) = N3.frac (97446694960547193525089092969967253493531627438135424108553047684623238774648529842252950248384608) (293573895188677511098945927353539021928746242326104046805351533263286422832287479089892351592521397985) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (293573895188677511098945927353539021928746242326104046805351533263286422832287479089892351592521397985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (293573895188677511098945927353539021928746242326104046805351533263286422832287479089892351592521397985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 293573895188677511098945927353539021928746242326104046805351533263286422832287479089892351592521397985 + (97446694960547193525089092969967253493531627438135424108553047684623238774648529842252950248384608 : Int) * 3) * (293573895188677511098945927353539021928746242326104046805351533263286422832287479089892351592521397985 : Int) = (97955411757853050893173731544149641229742279069472817692559064135446764182870474893139703481088850603 : Int) * 3 * 293573895188677511098945927353539021928746242326104046805351533263286422832287479089892351592521397985 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G027082F03LogY ^ 2) * q11EdgeS002G027082F03LogH2)) = N3.frac (97955411757853050893173731544149641229742279069472817692559064135446764182870474893139703481088850603) (293573895188677511098945927353539021928746242326104046805351533263286422832287479089892351592521397985) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (293573895188677511098945927353539021928746242326104046805351533263286422832287479089892351592521397985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (293573895188677511098945927353539021928746242326104046805351533263286422832287479089892351592521397985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (97955411757853050893173731544149641229742279069472817692559064135446764182870474893139703481088850603 : Int) * 293573895188677511098945927353539021928746242326104046805351533263286422832287479089892351592521397985 = (97955411757853050893173731544149641229742279069472817692559064135446764182870474893139703481088850603 : Int) * 293573895188677511098945927353539021928746242326104046805351533263286422832287479089892351592521397985 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G027082F03LogY ^ 2) * q11EdgeS002G027082F03LogH2)) = q11EdgeS002G027082F03LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G027082F03LogY ^ 2) 1 4 q11EdgeS002G027082F03LogH2 q11EdgeS002G027082F03LogH1 q11EdgeS002G027082F03LogH2_exact hBridge32
theorem q11EdgeS002G027082F03LogH0_exact : hsum (q11EdgeS002G027082F03LogY ^ 2) 0 6 = q11EdgeS002G027082F03LogH0 := by
  have hBridge1 : q11EdgeS002G027082F03LogY = N3.frac (93332872651) (2292356128203) := rfl
  have hInt2 : (2292356128203 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2292356128203 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5254896618509848972009209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (93332872651 : Int) * (93332872651 : Int) * (5254896618509848972009209 : Int) = (8711025117287783767801 : Int) * 2292356128203 * 2292356128203 := rfl
  have hBridge6 : (q11EdgeS002G027082F03LogY * q11EdgeS002G027082F03LogY) = N3.frac (8711025117287783767801) (5254896618509848972009209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G027082F03LogY ^ 2) = (q11EdgeS002G027082F03LogY * q11EdgeS002G027082F03LogY) := pow_two q11EdgeS002G027082F03LogY
  have hBridge8 : (q11EdgeS002G027082F03LogY ^ 2) = N3.frac (8711025117287783767801) (5254896618509848972009209) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G027082F03LogH0 = N3.frac (1543553761161943198662992603076056822472868687746850737136327783320091989681778319331990598506185258037882780307198234704877868) (1542700469109746273637194914089094599208895209716908078425324337620687782406646325365641740657923254809056931046470650974043865) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G027082F03LogH1 = N3.frac (97955411757853050893173731544149641229742279069472817692559064135446764182870474893139703481088850603) (293573895188677511098945927353539021928746242326104046805351533263286422832287479089892351592521397985) := rfl
  have hInt19 : (5254896618509848972009209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (293573895188677511098945927353539021928746242326104046805351533263286422832287479089892351592521397985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1542700469109746273637194914089094599208895209716908078425324337620687782406646325365641740657923254809056931046470650974043865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (8711025117287783767801 : Int) * (97955411757853050893173731544149641229742279069472817692559064135446764182870474893139703481088850603 : Int) * (1542700469109746273637194914089094599208895209716908078425324337620687782406646325365641740657923254809056931046470650974043865 : Int) = (853292052196925025797688986962223263973478029942658711003445699404207275131993966348857848262003228825849260727583730834003 : Int) * 5254896618509848972009209 * 293573895188677511098945927353539021928746242326104046805351533263286422832287479089892351592521397985 := rfl
  have hBridge23 : ((q11EdgeS002G027082F03LogY ^ 2) * q11EdgeS002G027082F03LogH1) = N3.frac (853292052196925025797688986962223263973478029942658711003445699404207275131993966348857848262003228825849260727583730834003) (1542700469109746273637194914089094599208895209716908078425324337620687782406646325365641740657923254809056931046470650974043865) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1542700469109746273637194914089094599208895209716908078425324337620687782406646325365641740657923254809056931046470650974043865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1542700469109746273637194914089094599208895209716908078425324337620687782406646325365641740657923254809056931046470650974043865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1542700469109746273637194914089094599208895209716908078425324337620687782406646325365641740657923254809056931046470650974043865 + (853292052196925025797688986962223263973478029942658711003445699404207275131993966348857848262003228825849260727583730834003 : Int) * 1) * (1542700469109746273637194914089094599208895209716908078425324337620687782406646325365641740657923254809056931046470650974043865 : Int) = (1543553761161943198662992603076056822472868687746850737136327783320091989681778319331990598506185258037882780307198234704877868 : Int) * 1 * 1542700469109746273637194914089094599208895209716908078425324337620687782406646325365641740657923254809056931046470650974043865 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G027082F03LogY ^ 2) * q11EdgeS002G027082F03LogH1)) = N3.frac (1543553761161943198662992603076056822472868687746850737136327783320091989681778319331990598506185258037882780307198234704877868) (1542700469109746273637194914089094599208895209716908078425324337620687782406646325365641740657923254809056931046470650974043865) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1542700469109746273637194914089094599208895209716908078425324337620687782406646325365641740657923254809056931046470650974043865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1542700469109746273637194914089094599208895209716908078425324337620687782406646325365641740657923254809056931046470650974043865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1543553761161943198662992603076056822472868687746850737136327783320091989681778319331990598506185258037882780307198234704877868 : Int) * 1542700469109746273637194914089094599208895209716908078425324337620687782406646325365641740657923254809056931046470650974043865 = (1543553761161943198662992603076056822472868687746850737136327783320091989681778319331990598506185258037882780307198234704877868 : Int) * 1542700469109746273637194914089094599208895209716908078425324337620687782406646325365641740657923254809056931046470650974043865 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G027082F03LogY ^ 2) * q11EdgeS002G027082F03LogH1)) = q11EdgeS002G027082F03LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G027082F03LogY ^ 2) 0 5 q11EdgeS002G027082F03LogH1 q11EdgeS002G027082F03LogH0 q11EdgeS002G027082F03LogH1_exact hBridge32
theorem q11EdgeS002G027082F03LogP0_exact : (q11EdgeS002G027082F03LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G027082F03LogP0 := by
  have hBridge1 : q11EdgeS002G027082F03LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G027082F03LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G027082F03LogP1_exact : (q11EdgeS002G027082F03LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G027082F03LogP1 := by
  have hBridge1 : q11EdgeS002G027082F03LogP1 = N3.frac (8711025117287783767801) (5254896618509848972009209) := rfl
  have hBridge2 : q11EdgeS002G027082F03LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G027082F03LogY = N3.frac (93332872651) (2292356128203) := rfl
  have hInt4 : (2292356128203 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2292356128203 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5254896618509848972009209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (93332872651 : Int) * (93332872651 : Int) * (5254896618509848972009209 : Int) = (8711025117287783767801 : Int) * 2292356128203 * 2292356128203 := rfl
  have hBridge8 : (q11EdgeS002G027082F03LogY * q11EdgeS002G027082F03LogY) = N3.frac (8711025117287783767801) (5254896618509848972009209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G027082F03LogY ^ 2) = (q11EdgeS002G027082F03LogY * q11EdgeS002G027082F03LogY) := pow_two q11EdgeS002G027082F03LogY
  have hBridge10 : (q11EdgeS002G027082F03LogY ^ 2) = N3.frac (8711025117287783767801) (5254896618509848972009209) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5254896618509848972009209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5254896618509848972009209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (8711025117287783767801 : Int) * (5254896618509848972009209 : Int) = (8711025117287783767801 : Int) * 1 * 5254896618509848972009209 := rfl
  have hBridge15 : (q11EdgeS002G027082F03LogP0 * (q11EdgeS002G027082F03LogY ^ 2)) = N3.frac (8711025117287783767801) (5254896618509848972009209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5254896618509848972009209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5254896618509848972009209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8711025117287783767801 : Int) * 5254896618509848972009209 = (8711025117287783767801 : Int) * 5254896618509848972009209 := rfl
  have hBridge19 : (q11EdgeS002G027082F03LogP0 * (q11EdgeS002G027082F03LogY ^ 2)) = q11EdgeS002G027082F03LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G027082F03LogY ^ 2) 0 q11EdgeS002G027082F03LogP0 q11EdgeS002G027082F03LogP1 q11EdgeS002G027082F03LogP0_exact hBridge19
theorem q11EdgeS002G027082F03LogP2_exact : (q11EdgeS002G027082F03LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G027082F03LogP2 := by
  have hBridge1 : q11EdgeS002G027082F03LogP2 = N3.frac (75881958594018646948241633212443739884375601) (27613938471226245201663884052169171182366380805681) := rfl
  have hBridge2 : q11EdgeS002G027082F03LogP1 = N3.frac (8711025117287783767801) (5254896618509848972009209) := rfl
  have hBridge3 : q11EdgeS002G027082F03LogY = N3.frac (93332872651) (2292356128203) := rfl
  have hInt4 : (2292356128203 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2292356128203 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5254896618509848972009209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (93332872651 : Int) * (93332872651 : Int) * (5254896618509848972009209 : Int) = (8711025117287783767801 : Int) * 2292356128203 * 2292356128203 := rfl
  have hBridge8 : (q11EdgeS002G027082F03LogY * q11EdgeS002G027082F03LogY) = N3.frac (8711025117287783767801) (5254896618509848972009209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G027082F03LogY ^ 2) = (q11EdgeS002G027082F03LogY * q11EdgeS002G027082F03LogY) := pow_two q11EdgeS002G027082F03LogY
  have hBridge10 : (q11EdgeS002G027082F03LogY ^ 2) = N3.frac (8711025117287783767801) (5254896618509848972009209) := hBridge9.trans hBridge8
  have hInt11 : (5254896618509848972009209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5254896618509848972009209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (27613938471226245201663884052169171182366380805681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (8711025117287783767801 : Int) * (8711025117287783767801 : Int) * (27613938471226245201663884052169171182366380805681 : Int) = (75881958594018646948241633212443739884375601 : Int) * 5254896618509848972009209 * 5254896618509848972009209 := rfl
  have hBridge15 : (q11EdgeS002G027082F03LogP1 * (q11EdgeS002G027082F03LogY ^ 2)) = N3.frac (75881958594018646948241633212443739884375601) (27613938471226245201663884052169171182366380805681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (27613938471226245201663884052169171182366380805681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (27613938471226245201663884052169171182366380805681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (75881958594018646948241633212443739884375601 : Int) * 27613938471226245201663884052169171182366380805681 = (75881958594018646948241633212443739884375601 : Int) * 27613938471226245201663884052169171182366380805681 := rfl
  have hBridge19 : (q11EdgeS002G027082F03LogP1 * (q11EdgeS002G027082F03LogY ^ 2)) = q11EdgeS002G027082F03LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G027082F03LogY ^ 2) 1 q11EdgeS002G027082F03LogP1 q11EdgeS002G027082F03LogP2 q11EdgeS002G027082F03LogP1_exact hBridge19
theorem q11EdgeS002G027082F03LogP3_exact : (q11EdgeS002G027082F03LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G027082F03LogP3 := by
  have hBridge1 : q11EdgeS002G027082F03LogP3 = N3.frac (661009647261488035484794424619515782519861455115631507546053823401) (145108391896185824365742521733357699675667924738331151765413401610771516329) := rfl
  have hBridge2 : q11EdgeS002G027082F03LogP2 = N3.frac (75881958594018646948241633212443739884375601) (27613938471226245201663884052169171182366380805681) := rfl
  have hBridge3 : q11EdgeS002G027082F03LogY = N3.frac (93332872651) (2292356128203) := rfl
  have hInt4 : (2292356128203 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2292356128203 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5254896618509848972009209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (93332872651 : Int) * (93332872651 : Int) * (5254896618509848972009209 : Int) = (8711025117287783767801 : Int) * 2292356128203 * 2292356128203 := rfl
  have hBridge8 : (q11EdgeS002G027082F03LogY * q11EdgeS002G027082F03LogY) = N3.frac (8711025117287783767801) (5254896618509848972009209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G027082F03LogY ^ 2) = (q11EdgeS002G027082F03LogY * q11EdgeS002G027082F03LogY) := pow_two q11EdgeS002G027082F03LogY
  have hBridge10 : (q11EdgeS002G027082F03LogY ^ 2) = N3.frac (8711025117287783767801) (5254896618509848972009209) := hBridge9.trans hBridge8
  have hInt11 : (27613938471226245201663884052169171182366380805681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5254896618509848972009209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (145108391896185824365742521733357699675667924738331151765413401610771516329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (75881958594018646948241633212443739884375601 : Int) * (8711025117287783767801 : Int) * (145108391896185824365742521733357699675667924738331151765413401610771516329 : Int) = (661009647261488035484794424619515782519861455115631507546053823401 : Int) * 27613938471226245201663884052169171182366380805681 * 5254896618509848972009209 := rfl
  have hBridge15 : (q11EdgeS002G027082F03LogP2 * (q11EdgeS002G027082F03LogY ^ 2)) = N3.frac (661009647261488035484794424619515782519861455115631507546053823401) (145108391896185824365742521733357699675667924738331151765413401610771516329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (145108391896185824365742521733357699675667924738331151765413401610771516329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (145108391896185824365742521733357699675667924738331151765413401610771516329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (661009647261488035484794424619515782519861455115631507546053823401 : Int) * 145108391896185824365742521733357699675667924738331151765413401610771516329 = (661009647261488035484794424619515782519861455115631507546053823401 : Int) * 145108391896185824365742521733357699675667924738331151765413401610771516329 := rfl
  have hBridge19 : (q11EdgeS002G027082F03LogP2 * (q11EdgeS002G027082F03LogY ^ 2)) = q11EdgeS002G027082F03LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G027082F03LogY ^ 2) 2 q11EdgeS002G027082F03LogP2 q11EdgeS002G027082F03LogP3 q11EdgeS002G027082F03LogP2_exact hBridge19
theorem q11EdgeS002G027082F03LogP4_exact : (q11EdgeS002G027082F03LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G027082F03LogP4 := by
  have hBridge1 : q11EdgeS002G027082F03LogP4 = N3.frac (5758071640064360390744752492775860877069344814602184825219936771253106495744481644111201) (762529597892668859997262148970231225788951278769101420273640346138406293070876569064655458681873761) := rfl
  have hBridge2 : q11EdgeS002G027082F03LogP3 = N3.frac (661009647261488035484794424619515782519861455115631507546053823401) (145108391896185824365742521733357699675667924738331151765413401610771516329) := rfl
  have hBridge3 : q11EdgeS002G027082F03LogY = N3.frac (93332872651) (2292356128203) := rfl
  have hInt4 : (2292356128203 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2292356128203 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5254896618509848972009209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (93332872651 : Int) * (93332872651 : Int) * (5254896618509848972009209 : Int) = (8711025117287783767801 : Int) * 2292356128203 * 2292356128203 := rfl
  have hBridge8 : (q11EdgeS002G027082F03LogY * q11EdgeS002G027082F03LogY) = N3.frac (8711025117287783767801) (5254896618509848972009209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G027082F03LogY ^ 2) = (q11EdgeS002G027082F03LogY * q11EdgeS002G027082F03LogY) := pow_two q11EdgeS002G027082F03LogY
  have hBridge10 : (q11EdgeS002G027082F03LogY ^ 2) = N3.frac (8711025117287783767801) (5254896618509848972009209) := hBridge9.trans hBridge8
  have hInt11 : (145108391896185824365742521733357699675667924738331151765413401610771516329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5254896618509848972009209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (762529597892668859997262148970231225788951278769101420273640346138406293070876569064655458681873761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (661009647261488035484794424619515782519861455115631507546053823401 : Int) * (8711025117287783767801 : Int) * (762529597892668859997262148970231225788951278769101420273640346138406293070876569064655458681873761 : Int) = (5758071640064360390744752492775860877069344814602184825219936771253106495744481644111201 : Int) * 145108391896185824365742521733357699675667924738331151765413401610771516329 * 5254896618509848972009209 := rfl
  have hBridge15 : (q11EdgeS002G027082F03LogP3 * (q11EdgeS002G027082F03LogY ^ 2)) = N3.frac (5758071640064360390744752492775860877069344814602184825219936771253106495744481644111201) (762529597892668859997262148970231225788951278769101420273640346138406293070876569064655458681873761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (762529597892668859997262148970231225788951278769101420273640346138406293070876569064655458681873761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (762529597892668859997262148970231225788951278769101420273640346138406293070876569064655458681873761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (5758071640064360390744752492775860877069344814602184825219936771253106495744481644111201 : Int) * 762529597892668859997262148970231225788951278769101420273640346138406293070876569064655458681873761 = (5758071640064360390744752492775860877069344814602184825219936771253106495744481644111201 : Int) * 762529597892668859997262148970231225788951278769101420273640346138406293070876569064655458681873761 := rfl
  have hBridge19 : (q11EdgeS002G027082F03LogP3 * (q11EdgeS002G027082F03LogY ^ 2)) = q11EdgeS002G027082F03LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G027082F03LogY ^ 2) 3 q11EdgeS002G027082F03LogP3 q11EdgeS002G027082F03LogP4 q11EdgeS002G027082F03LogP3_exact hBridge19
theorem q11EdgeS002G027082F03LogP5_exact : (q11EdgeS002G027082F03LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G027082F03LogP5 := by
  have hBridge1 : q11EdgeS002G027082F03LogP5 = N3.frac (50158706683743106412163278439904554632288936307317744909067802815466074301240238867569381752131521587607239001) (4007014205479860451005701075556089868075052492771189814091751526287500733523756689261407118592008454049498522198625067465049) := rfl
  have hBridge2 : q11EdgeS002G027082F03LogP4 = N3.frac (5758071640064360390744752492775860877069344814602184825219936771253106495744481644111201) (762529597892668859997262148970231225788951278769101420273640346138406293070876569064655458681873761) := rfl
  have hBridge3 : q11EdgeS002G027082F03LogY = N3.frac (93332872651) (2292356128203) := rfl
  have hInt4 : (2292356128203 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2292356128203 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5254896618509848972009209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (93332872651 : Int) * (93332872651 : Int) * (5254896618509848972009209 : Int) = (8711025117287783767801 : Int) * 2292356128203 * 2292356128203 := rfl
  have hBridge8 : (q11EdgeS002G027082F03LogY * q11EdgeS002G027082F03LogY) = N3.frac (8711025117287783767801) (5254896618509848972009209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G027082F03LogY ^ 2) = (q11EdgeS002G027082F03LogY * q11EdgeS002G027082F03LogY) := pow_two q11EdgeS002G027082F03LogY
  have hBridge10 : (q11EdgeS002G027082F03LogY ^ 2) = N3.frac (8711025117287783767801) (5254896618509848972009209) := hBridge9.trans hBridge8
  have hInt11 : (762529597892668859997262148970231225788951278769101420273640346138406293070876569064655458681873761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5254896618509848972009209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4007014205479860451005701075556089868075052492771189814091751526287500733523756689261407118592008454049498522198625067465049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5758071640064360390744752492775860877069344814602184825219936771253106495744481644111201 : Int) * (8711025117287783767801 : Int) * (4007014205479860451005701075556089868075052492771189814091751526287500733523756689261407118592008454049498522198625067465049 : Int) = (50158706683743106412163278439904554632288936307317744909067802815466074301240238867569381752131521587607239001 : Int) * 762529597892668859997262148970231225788951278769101420273640346138406293070876569064655458681873761 * 5254896618509848972009209 := rfl
  have hBridge15 : (q11EdgeS002G027082F03LogP4 * (q11EdgeS002G027082F03LogY ^ 2)) = N3.frac (50158706683743106412163278439904554632288936307317744909067802815466074301240238867569381752131521587607239001) (4007014205479860451005701075556089868075052492771189814091751526287500733523756689261407118592008454049498522198625067465049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4007014205479860451005701075556089868075052492771189814091751526287500733523756689261407118592008454049498522198625067465049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4007014205479860451005701075556089868075052492771189814091751526287500733523756689261407118592008454049498522198625067465049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (50158706683743106412163278439904554632288936307317744909067802815466074301240238867569381752131521587607239001 : Int) * 4007014205479860451005701075556089868075052492771189814091751526287500733523756689261407118592008454049498522198625067465049 = (50158706683743106412163278439904554632288936307317744909067802815466074301240238867569381752131521587607239001 : Int) * 4007014205479860451005701075556089868075052492771189814091751526287500733523756689261407118592008454049498522198625067465049 := rfl
  have hBridge19 : (q11EdgeS002G027082F03LogP4 * (q11EdgeS002G027082F03LogY ^ 2)) = q11EdgeS002G027082F03LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G027082F03LogY ^ 2) 4 q11EdgeS002G027082F03LogP4 q11EdgeS002G027082F03LogP5 q11EdgeS002G027082F03LogP4_exact hBridge19
theorem q11EdgeS002G027082F03LogP6_exact : (q11EdgeS002G027082F03LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G027082F03LogP6 := by
  have hBridge1 : q11EdgeS002G027082F03LogP6 = N3.frac (436933753772756837129430865672325581609216025257159064986094919659566407724303287804777655411561514984486919214113768664850495206801) (21056445398697047824592017492125636211456537763218271965787325553522006216621592414296560065263342281051144084765112655783937825655695016825913636241) := rfl
  have hBridge2 : q11EdgeS002G027082F03LogP5 = N3.frac (50158706683743106412163278439904554632288936307317744909067802815466074301240238867569381752131521587607239001) (4007014205479860451005701075556089868075052492771189814091751526287500733523756689261407118592008454049498522198625067465049) := rfl
  have hBridge3 : q11EdgeS002G027082F03LogY = N3.frac (93332872651) (2292356128203) := rfl
  have hInt4 : (2292356128203 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2292356128203 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5254896618509848972009209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (93332872651 : Int) * (93332872651 : Int) * (5254896618509848972009209 : Int) = (8711025117287783767801 : Int) * 2292356128203 * 2292356128203 := rfl
  have hBridge8 : (q11EdgeS002G027082F03LogY * q11EdgeS002G027082F03LogY) = N3.frac (8711025117287783767801) (5254896618509848972009209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G027082F03LogY ^ 2) = (q11EdgeS002G027082F03LogY * q11EdgeS002G027082F03LogY) := pow_two q11EdgeS002G027082F03LogY
  have hBridge10 : (q11EdgeS002G027082F03LogY ^ 2) = N3.frac (8711025117287783767801) (5254896618509848972009209) := hBridge9.trans hBridge8
  have hInt11 : (4007014205479860451005701075556089868075052492771189814091751526287500733523756689261407118592008454049498522198625067465049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5254896618509848972009209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (21056445398697047824592017492125636211456537763218271965787325553522006216621592414296560065263342281051144084765112655783937825655695016825913636241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (50158706683743106412163278439904554632288936307317744909067802815466074301240238867569381752131521587607239001 : Int) * (8711025117287783767801 : Int) * (21056445398697047824592017492125636211456537763218271965787325553522006216621592414296560065263342281051144084765112655783937825655695016825913636241 : Int) = (436933753772756837129430865672325581609216025257159064986094919659566407724303287804777655411561514984486919214113768664850495206801 : Int) * 4007014205479860451005701075556089868075052492771189814091751526287500733523756689261407118592008454049498522198625067465049 * 5254896618509848972009209 := rfl
  have hBridge15 : (q11EdgeS002G027082F03LogP5 * (q11EdgeS002G027082F03LogY ^ 2)) = N3.frac (436933753772756837129430865672325581609216025257159064986094919659566407724303287804777655411561514984486919214113768664850495206801) (21056445398697047824592017492125636211456537763218271965787325553522006216621592414296560065263342281051144084765112655783937825655695016825913636241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (21056445398697047824592017492125636211456537763218271965787325553522006216621592414296560065263342281051144084765112655783937825655695016825913636241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (21056445398697047824592017492125636211456537763218271965787325553522006216621592414296560065263342281051144084765112655783937825655695016825913636241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (436933753772756837129430865672325581609216025257159064986094919659566407724303287804777655411561514984486919214113768664850495206801 : Int) * 21056445398697047824592017492125636211456537763218271965787325553522006216621592414296560065263342281051144084765112655783937825655695016825913636241 = (436933753772756837129430865672325581609216025257159064986094919659566407724303287804777655411561514984486919214113768664850495206801 : Int) * 21056445398697047824592017492125636211456537763218271965787325553522006216621592414296560065263342281051144084765112655783937825655695016825913636241 := rfl
  have hBridge19 : (q11EdgeS002G027082F03LogP5 * (q11EdgeS002G027082F03LogY ^ 2)) = q11EdgeS002G027082F03LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G027082F03LogY ^ 2) 5 q11EdgeS002G027082F03LogP5 q11EdgeS002G027082F03LogP6 q11EdgeS002G027082F03LogP5_exact hBridge19
def q11EdgeS002G027082F03LogPositive : QI := ⟨((3900199287277 : Rat) / 1099511627776), ((3900199287279 : Rat) / 1099511627776)⟩
theorem q11EdgeS002G027082F03LogPositive_exact : logPos q11EdgeS002G027082F03LogArgument q11EdgeS002G027082F03LogK = q11EdgeS002G027082F03LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G027082F03LogArgument q11EdgeS002G027082F03LogK q11EdgeS002G027082F03LogDown q11EdgeS002G027082F03LogUp q11EdgeS002G027082F03LogY q11EdgeS002G027082F03LogH0 q11EdgeS002G027082F03LogP6 q11EdgeS002G027082F03LogPositive
    q11EdgeS002G027082F03LogDown_exact q11EdgeS002G027082F03LogUp_exact q11EdgeS002G027082F03LogY_exact q11EdgeS002G027082F03LogH0_exact q11EdgeS002G027082F03LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G027082F03LogDown = N3.frac (1192844500427) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G027082F03LogUp = N3.frac (298211125107) (274877906944) := rfl
  have hBridge6 : q11EdgeS002G027082F03LogY = N3.frac (93332872651) (2292356128203) := rfl
  have hBridge7 : q11EdgeS002G027082F03LogH0 = N3.frac (1543553761161943198662992603076056822472868687746850737136327783320091989681778319331990598506185258037882780307198234704877868) (1542700469109746273637194914089094599208895209716908078425324337620687782406646325365641740657923254809056931046470650974043865) := rfl
  have hBridge8 : q11EdgeS002G027082F03LogP6 = N3.frac (436933753772756837129430865672325581609216025257159064986094919659566407724303287804777655411561514984486919214113768664850495206801) (21056445398697047824592017492125636211456537763218271965787325553522006216621592414296560065263342281051144084765112655783937825655695016825913636241) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1192844500427 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1192844500426 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G027082F03LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (2292356128203 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2292356128202 rfl
  have hInt15 : (0 : Int) * 2292356128203 ≤ (93332872651 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 93332872651 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS002G027082F03LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2292356128203 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1542700469109746273637194914089094599208895209716908078425324337620687782406646325365641740657923254809056931046470650974043865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (3536418874345369770126667103590920110028301089743805106363529175652665418111605911709159888899002398268805546511489006534932165021285624595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (93332872651 : Int) * (1543553761161943198662992603076056822472868687746850737136327783320091989681778319331990598506185258037882780307198234704877868 : Int) * (3536418874345369770126667103590920110028301089743805106363529175652665418111605911709159888899002398268805546511489006534932165021285624595 : Int) = (144064306620499714348508682089452602279099968136122303975450357426407267642574621893425489920707059524263287668077543498322374622552388068 : Int) * 2292356128203 * 1542700469109746273637194914089094599208895209716908078425324337620687782406646325365641740657923254809056931046470650974043865 := rfl
  have hBridge21 : (q11EdgeS002G027082F03LogY * q11EdgeS002G027082F03LogH0) = N3.frac (144064306620499714348508682089452602279099968136122303975450357426407267642574621893425489920707059524263287668077543498322374622552388068) (3536418874345369770126667103590920110028301089743805106363529175652665418111605911709159888899002398268805546511489006534932165021285624595) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (3536418874345369770126667103590920110028301089743805106363529175652665418111605911709159888899002398268805546511489006534932165021285624595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (3536418874345369770126667103590920110028301089743805106363529175652665418111605911709159888899002398268805546511489006534932165021285624595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (144064306620499714348508682089452602279099968136122303975450357426407267642574621893425489920707059524263287668077543498322374622552388068 : Int) * (3536418874345369770126667103590920110028301089743805106363529175652665418111605911709159888899002398268805546511489006534932165021285624595 : Int) = (288128613240999428697017364178905204558199936272244607950900714852814535285149243786850979841414119048526575336155086996644749245104776136 : Int) * 1 * 3536418874345369770126667103590920110028301089743805106363529175652665418111605911709159888899002398268805546511489006534932165021285624595 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS002G027082F03LogY * q11EdgeS002G027082F03LogH0)) = N3.frac (288128613240999428697017364178905204558199936272244607950900714852814535285149243786850979841414119048526575336155086996644749245104776136) (3536418874345369770126667103590920110028301089743805106363529175652665418111605911709159888899002398268805546511489006534932165021285624595) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2292356128203 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (21056445398697047824592017492125636211456537763218271965787325553522006216621592414296560065263342281051144084765112655783937825655695016825913636241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (48268871647875039212148081106349573466132602298102495908276491286401990020891570090005217535028704304977546907175639686303982387736967468528052321651479703004923 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (93332872651 : Int) * (436933753772756837129430865672325581609216025257159064986094919659566407724303287804777655411561514984486919214113768664850495206801 : Int) * (48268871647875039212148081106349573466132602298102495908276491286401990020891570090005217535028704304977546907175639686303982387736967468528052321651479703004923 : Int) = (40780282397796104672990719389903851003342466933274826538397430222384387806009941478383914261897631871099745871586205372622165569090643642099451 : Int) * 2292356128203 * 21056445398697047824592017492125636211456537763218271965787325553522006216621592414296560065263342281051144084765112655783937825655695016825913636241 := rfl
  have hBridge31 : (q11EdgeS002G027082F03LogY * q11EdgeS002G027082F03LogP6) = N3.frac (40780282397796104672990719389903851003342466933274826538397430222384387806009941478383914261897631871099745871586205372622165569090643642099451) (48268871647875039212148081106349573466132602298102495908276491286401990020891570090005217535028704304977546907175639686303982387736967468528052321651479703004923) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2292356128203 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2292356128203 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (5254896618509848972009209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (93332872651 : Int) * (93332872651 : Int) * (5254896618509848972009209 : Int) = (8711025117287783767801 : Int) * 2292356128203 * 2292356128203 := rfl
  have hBridge36 : (q11EdgeS002G027082F03LogY * q11EdgeS002G027082F03LogY) = N3.frac (8711025117287783767801) (5254896618509848972009209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS002G027082F03LogY ^ 2) = (q11EdgeS002G027082F03LogY * q11EdgeS002G027082F03LogY) := pow_two q11EdgeS002G027082F03LogY
  have hBridge38 : (q11EdgeS002G027082F03LogY ^ 2) = N3.frac (8711025117287783767801) (5254896618509848972009209) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (5254896618509848972009209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (5254896618509848972009209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 5254896618509848972009209 - (8711025117287783767801 : Int) * 1) * (5254896618509848972009209 : Int) = (5246185593392561188241408 : Int) * 1 * 5254896618509848972009209 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS002G027082F03LogY ^ 2)) = N3.frac (5246185593392561188241408) (5254896618509848972009209) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (48268871647875039212148081106349573466132602298102495908276491286401990020891570090005217535028704304977546907175639686303982387736967468528052321651479703004923 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5254896618509848972009209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (48188856495564199973321048391802342911629499002154877509967309713276845622676119644775563641089050624083846917832848973252621207255858323059865698718944776421376 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (5246185593392561188241408 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (40780282397796104672990719389903851003342466933274826538397430222384387806009941478383914261897631871099745871586205372622165569090643642099451 : Int) * 5254896618509848972009209 * (48188856495564199973321048391802342911629499002154877509967309713276845622676119644775563641089050624083846917832848973252621207255858323059865698718944776421376 : Int) = (40780282397796104672990719389903851003342466933274826538397430222384387806009941478383914261897631871099745871586205372622165569090643642099451 : Int) * 48268871647875039212148081106349573466132602298102495908276491286401990020891570090005217535028704304977546907175639686303982387736967468528052321651479703004923 * (5246185593392561188241408 : Int) := rfl
  have hBridge49 : ((q11EdgeS002G027082F03LogY * q11EdgeS002G027082F03LogP6) / ((1 : Rat) - (q11EdgeS002G027082F03LogY ^ 2))) = N3.frac (40780282397796104672990719389903851003342466933274826538397430222384387806009941478383914261897631871099745871586205372622165569090643642099451) (48188856495564199973321048391802342911629499002154877509967309713276845622676119644775563641089050624083846917832848973252621207255858323059865698718944776421376) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (48188856495564199973321048391802342911629499002154877509967309713276845622676119644775563641089050624083846917832848973252621207255858323059865698718944776421376 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (24094428247782099986660524195901171455814749501077438754983654856638422811338059822387781820544525312041923458916424486626310603627929161529932849359472388210688 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (40780282397796104672990719389903851003342466933274826538397430222384387806009941478383914261897631871099745871586205372622165569090643642099451 : Int) * (24094428247782099986660524195901171455814749501077438754983654856638422811338059822387781820544525312041923458916424486626310603627929161529932849359472388210688 : Int) = (40780282397796104672990719389903851003342466933274826538397430222384387806009941478383914261897631871099745871586205372622165569090643642099451 : Int) * 1 * 48188856495564199973321048391802342911629499002154877509967309713276845622676119644775563641089050624083846917832848973252621207255858323059865698718944776421376 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS002G027082F03LogY * q11EdgeS002G027082F03LogP6) / ((1 : Rat) - (q11EdgeS002G027082F03LogY ^ 2)))) = N3.frac (40780282397796104672990719389903851003342466933274826538397430222384387806009941478383914261897631871099745871586205372622165569090643642099451) (24094428247782099986660524195901171455814749501077438754983654856638422811338059822387781820544525312041923458916424486626310603627929161529932849359472388210688) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge60 : (q11EdgeS002G027082F03LogK : Rat) = (5 : Rat) := by simp only [q11EdgeS002G027082F03LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS002G027082F03LogK : Rat) = N3.frac (5) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (5 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS002G027082F03LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((298211125107 : Int) * 1099511627776 - (1192844500427 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge70 : (q11EdgeS002G027082F03LogUp - q11EdgeS002G027082F03LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1192844500427 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1192844500427 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 1099511627776 * (1192844500427 : Int) = (1 : Int) * 1099511627776 * (1192844500427 : Int) := rfl
  have hBridge76 : ((q11EdgeS002G027082F03LogUp - q11EdgeS002G027082F03LogDown) / q11EdgeS002G027082F03LogDown) = N3.frac (1) (1192844500427) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (3536418874345369770126667103590920110028301089743805106363529175652665418111605911709159888899002398268805546511489006534932165021285624595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (24094428247782099986660524195901171455814749501077438754983654856638422811338059822387781820544525312041923458916424486626310603627929161529932849359472388210688 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (3092118291798702831621433938473983670162892852638271306889569039935264260788384343873098666969880748378713510560941142450376527465584242396341382334465623153704960 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((288128613240999428697017364178905204558199936272244607950900714852814535285149243786850979841414119048526575336155086996644749245104776136 : Int) * 24094428247782099986660524195901171455814749501077438754983654856638422811338059822387781820544525312041923458916424486626310603627929161529932849359472388210688 - (40780282397796104672990719389903851003342466933274826538397430222384387806009941478383914261897631871099745871586205372622165569090643642099451 : Int) * 3536418874345369770126667103590920110028301089743805106363529175652665418111605911709159888899002398268805546511489006534932165021285624595) * (3092118291798702831621433938473983670162892852638271306889569039935264260788384343873098666969880748378713510560941142450376527465584242396341382334465623153704960 : Int) = (251929363304851386521823605004185296514113624158575607529465267992005025426133332876639686647781730968859784210034755063909040918297484573402061696398143158143703 : Int) * 3536418874345369770126667103590920110028301089743805106363529175652665418111605911709159888899002398268805546511489006534932165021285624595 * 24094428247782099986660524195901171455814749501077438754983654856638422811338059822387781820544525312041923458916424486626310603627929161529932849359472388210688 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS002G027082F03LogY * q11EdgeS002G027082F03LogH0)) - ((2 : Rat) * ((q11EdgeS002G027082F03LogY * q11EdgeS002G027082F03LogP6) / ((1 : Rat) - (q11EdgeS002G027082F03LogY ^ 2))))) = N3.frac (251929363304851386521823605004185296514113624158575607529465267992005025426133332876639686647781730968859784210034755063909040918297484573402061696398143158143703) (3092118291798702831621433938473983670162892852638271306889569039935264260788384343873098666969880748378713510560941142450376527465584242396341382334465623153704960) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (5 : Int) * (693147180559945309417 : Int) * (200000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS002G027082F03LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (3092118291798702831621433938473983670162892852638271306889569039935264260788384343873098666969880748378713510560941142450376527465584242396341382334465623153704960 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (58977475963567787773541144151191399958856446316495348108092671202378545013206183316671346034429182975363035403460333680160074757873234603812053343476593459200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((251929363304851386521823605004185296514113624158575607529465267992005025426133332876639686647781730968859784210034755063909040918297484573402061696398143158143703 : Int) * 200000000000000000000 + (693147180559945309417 : Int) * 3092118291798702831621433938473983670162892852638271306889569039935264260788384343873098666969880748378713510560941142450376527465584242396341382334465623153704960) * (58977475963567787773541144151191399958856446316495348108092671202378545013206183316671346034429182975363035403460333680160074757873234603812053343476593459200000000000000000000 : Int) = (209205527170093098292919791559397718632728745772748446189276410747252417556935789818184872435667905152109805315564516049927050912735301954651970982457656574973668223968872373307 : Int) * 3092118291798702831621433938473983670162892852638271306889569039935264260788384343873098666969880748378713510560941142450376527465584242396341382334465623153704960 * 200000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS002G027082F03LogY * q11EdgeS002G027082F03LogH0)) - ((2 : Rat) * ((q11EdgeS002G027082F03LogY * q11EdgeS002G027082F03LogP6) / ((1 : Rat) - (q11EdgeS002G027082F03LogY ^ 2))))) + ((q11EdgeS002G027082F03LogK : Rat) * L2.lo)) = N3.frac (209205527170093098292919791559397718632728745772748446189276410747252417556935789818184872435667905152109805315564516049927050912735301954651970982457656574973668223968872373307) (58977475963567787773541144151191399958856446316495348108092671202378545013206183316671346034429182975363035403460333680160074757873234603812053343476593459200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (3536418874345369770126667103590920110028301089743805106363529175652665418111605911709159888899002398268805546511489006534932165021285624595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (24094428247782099986660524195901171455814749501077438754983654856638422811338059822387781820544525312041923458916424486626310603627929161529932849359472388210688 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (9276354875396108494864301815421951010488678557914813920668707119805792782365153031619296000909642245136140531682823427351129582396752727189024147003396869461114880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((288128613240999428697017364178905204558199936272244607950900714852814535285149243786850979841414119048526575336155086996644749245104776136 : Int) * 24094428247782099986660524195901171455814749501077438754983654856638422811338059822387781820544525312041923458916424486626310603627929161529932849359472388210688 + (40780282397796104672990719389903851003342466933274826538397430222384387806009941478383914261897631871099745871586205372622165569090643642099451 : Int) * 3536418874345369770126667103590920110028301089743805106363529175652665418111605911709159888899002398268805546511489006534932165021285624595) * (9276354875396108494864301815421951010488678557914813920668707119805792782365153031619296000909642245136140531682823427351129582396752727189024147003396869461114880 : Int) = (755788089914554190966288261315556487745194802701692095162095342597631510844421269865897670571000131262193334291280805938531443876270590639273673288990033891008379 : Int) * 3536418874345369770126667103590920110028301089743805106363529175652665418111605911709159888899002398268805546511489006534932165021285624595 * 24094428247782099986660524195901171455814749501077438754983654856638422811338059822387781820544525312041923458916424486626310603627929161529932849359472388210688 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS002G027082F03LogY * q11EdgeS002G027082F03LogH0)) + ((2 : Rat) * ((q11EdgeS002G027082F03LogY * q11EdgeS002G027082F03LogP6) / ((1 : Rat) - (q11EdgeS002G027082F03LogY ^ 2))))) = N3.frac (755788089914554190966288261315556487745194802701692095162095342597631510844421269865897670571000131262193334291280805938531443876270590639273673288990033891008379) (9276354875396108494864301815421951010488678557914813920668707119805792782365153031619296000909642245136140531682823427351129582396752727189024147003396869461114880) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (9276354875396108494864301815421951010488678557914813920668707119805792782365153031619296000909642245136140531682823427351129582396752727189024147003396869461114880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1192844500427 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (9276354875396108494864301815421951010488678557914813920668707119805792782365153031619296000909642245136140531682823427351129582396752727189024147003396869461114880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((755788089914554190966288261315556487745194802701692095162095342597631510844421269865897670571000131262193334291280805938531443876270590639273673288990033891008379 : Int) * 1192844500427 + (1 : Int) * 9276354875396108494864301815421951010488678557914813920668707119805792782365153031619296000909642245136140531682823427351129582396752727189024147003396869461114880) * (9276354875396108494864301815421951010488678557914813920668707119805792782365153031619296000909642245136140531682823427351129582396752727189024147003396869461114880 : Int) = (755788089922330858312346755560277677114744650271673675867319434220251240404265129028019661467041657117658913170046930400227572987992095371610260502563388512509819 : Int) * 9276354875396108494864301815421951010488678557914813920668707119805792782365153031619296000909642245136140531682823427351129582396752727189024147003396869461114880 * 1192844500427 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS002G027082F03LogY * q11EdgeS002G027082F03LogH0)) + ((2 : Rat) * ((q11EdgeS002G027082F03LogY * q11EdgeS002G027082F03LogP6) / ((1 : Rat) - (q11EdgeS002G027082F03LogY ^ 2))))) + ((q11EdgeS002G027082F03LogUp - q11EdgeS002G027082F03LogDown) / q11EdgeS002G027082F03LogDown)) = N3.frac (755788089922330858312346755560277677114744650271673675867319434220251240404265129028019661467041657117658913170046930400227572987992095371610260502563388512509819) (9276354875396108494864301815421951010488678557914813920668707119805792782365153031619296000909642245136140531682823427351129582396752727189024147003396869461114880) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (5 : Int) * (693147180559945309418 : Int) * (100000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS002G027082F03LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (9276354875396108494864301815421951010488678557914813920668707119805792782365153031619296000909642245136140531682823427351129582396752727189024147003396869461114880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (176932427890703363320623432453574199876569338949486044324278013607135635039618549950014038103287548926089106210381001040480224273619703811436160030429780377600000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((755788089922330858312346755560277677114744650271673675867319434220251240404265129028019661467041657117658913170046930400227572987992095371610260502563388512509819 : Int) * 100000000000000000000 + (346573590279972654709 : Int) * 9276354875396108494864301815421951010488678557914813920668707119805792782365153031619296000909642245136140531682823427351129582396752727189024147003396869461114880) * (176932427890703363320623432453574199876569338949486044324278013607135635039618549950014038103287548926089106210381001040480224273619703811436160030429780377600000000000000000000 : Int) = (627616581510427623636870521889739144554167783469846302319266744125184114123467141678926137643832371259421915499315215562237305709311743853537206498347867542037242898511402740559 : Int) * 9276354875396108494864301815421951010488678557914813920668707119805792782365153031619296000909642245136140531682823427351129582396752727189024147003396869461114880 * 100000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS002G027082F03LogY * q11EdgeS002G027082F03LogH0)) + ((2 : Rat) * ((q11EdgeS002G027082F03LogY * q11EdgeS002G027082F03LogP6) / ((1 : Rat) - (q11EdgeS002G027082F03LogY ^ 2))))) + ((q11EdgeS002G027082F03LogUp - q11EdgeS002G027082F03LogDown) / q11EdgeS002G027082F03LogDown)) + ((q11EdgeS002G027082F03LogK : Rat) * L2.hi)) = N3.frac (627616581510427623636870521889739144554167783469846302319266744125184114123467141678926137643832371259421915499315215562237305709311743853537206498347867542037242898511402740559) (176932427890703363320623432453574199876569338949486044324278013607135635039618549950014038103287548926089106210381001040480224273619703811436160030429780377600000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (58977475963567787773541144151191399958856446316495348108092671202378545013206183316671346034429182975363035403460333680160074757873234603812053343476593459200000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (3900199287277 : Int) * 58977475963567787773541144151191399958856446316495348108092671202378545013206183316671346034429182975363035403460333680160074757873234603812053343476593459200000000000000000000 ≤ (209205527170093098292919791559397718632728745772748446189276410747252417556935789818184872435667905152109805315564516049927050912735301954651970982457656574973668223968872373307 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 21772637070641776368195754108669325709354391277003996926382259914692697373664381911192491515895992299486831500047389188590434675879232999421234839966954675381802329975902175232 rfl
  have hInt114 : (209205527170093098292919791559397718632728745772748446189276410747252417556935789818184872435667905152109805315564516049927050912735301954651970982457656574973668223968872373307 : Int) * 1099511627776 < ((3900199287277 : Int)+1) * 58977475963567787773541144151191399958856446316495348108092671202378545013206183316671346034429182975363035403460333680160074757873234603812053343476593459200000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 37204838892926011405345390042522074249502055039491351181710411287685847639541801405478854518533190675876203903412944491569640081994001604390818503509638783818197670024097824767 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS002G027082F03LogY * q11EdgeS002G027082F03LogH0)) - ((2 : Rat) * ((q11EdgeS002G027082F03LogY * q11EdgeS002G027082F03LogP6) / ((1 : Rat) - (q11EdgeS002G027082F03LogY ^ 2))))) + ((q11EdgeS002G027082F03LogK : Rat) * L2.lo))) = N3.frac (3900199287277) 1099511627776 := root129_rdn_cert (3900199287277 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (176932427890703363320623432453574199876569338949486044324278013607135635039618549950014038103287548926089106210381001040480224273619703811436160030429780377600000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((3900199287279 : Int)-1) * 176932427890703363320623432453574199876569338949486044324278013607135635039618549950014038103287548926089106210381001040480224273619703811436160030429780377600000000000000000000 < (627616581510427623636870521889739144554167783469846302319266744125184114123467141678926137643832371259421915499315215562237305709311743853537206498347867542037242898511402740559 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 51474677598001999481657238493934065415537957634956097348880758993716580213497219905926580104663145771972693246719898012729702455085396098928675102215330384568794569133506166783 rfl
  have hInt118 : (627616581510427623636870521889739144554167783469846302319266744125184114123467141678926137643832371259421915499315215562237305709311743853537206498347867542037242898511402740559 : Int) * 1099511627776 ≤ (3900199287279 : Int) * 176932427890703363320623432453574199876569338949486044324278013607135635039618549950014038103287548926089106210381001040480224273619703811436160030429780377600000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 125457750292701363838966193959640134461031381314529946975397254613419054826121330044087457998624403154116412963661103027750521818534307712507484928214449993031205430866493833216 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS002G027082F03LogY * q11EdgeS002G027082F03LogH0)) + ((2 : Rat) * ((q11EdgeS002G027082F03LogY * q11EdgeS002G027082F03LogP6) / ((1 : Rat) - (q11EdgeS002G027082F03LogY ^ 2))))) + ((q11EdgeS002G027082F03LogUp - q11EdgeS002G027082F03LogDown) / q11EdgeS002G027082F03LogDown)) + ((q11EdgeS002G027082F03LogK : Rat) * L2.hi))) = N3.frac (3900199287279) 1099511627776 := root129_rup_cert (3900199287279 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS002G027082F03LogPositive.lo = N3.frac (3900199287277) (1099511627776) := rfl
  have hBridge121 : q11EdgeS002G027082F03LogPositive.hi = N3.frac (3900199287279) (1099511627776) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (3900199287277 : Int) * 1099511627776 = (3900199287277 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS002G027082F03LogY * q11EdgeS002G027082F03LogH0)) - ((2 : Rat) * ((q11EdgeS002G027082F03LogY * q11EdgeS002G027082F03LogP6) / ((1 : Rat) - (q11EdgeS002G027082F03LogY ^ 2))))) + ((q11EdgeS002G027082F03LogK : Rat) * L2.lo))) = q11EdgeS002G027082F03LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (3900199287279 : Int) * 1099511627776 = (3900199287279 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS002G027082F03LogY * q11EdgeS002G027082F03LogH0)) + ((2 : Rat) * ((q11EdgeS002G027082F03LogY * q11EdgeS002G027082F03LogP6) / ((1 : Rat) - (q11EdgeS002G027082F03LogY ^ 2))))) + ((q11EdgeS002G027082F03LogUp - q11EdgeS002G027082F03LogDown) / q11EdgeS002G027082F03LogDown)) + ((q11EdgeS002G027082F03LogK : Rat) * L2.hi))) = q11EdgeS002G027082F03LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS002G027082F03LogValue : QI := ⟨((3900199287277 : Rat) / 1099511627776), ((3900199287279 : Rat) / 1099511627776)⟩
theorem q11EdgeS002G027082F03LogValue_exact : logI q11EdgeS002G027082F03LogArgument = q11EdgeS002G027082F03LogValue := by
  refine q11LogI082_exact q11EdgeS002G027082F03LogArgument q11EdgeS002G027082F03LogK q11EdgeS002G027082F03LogPositive q11EdgeS002G027082F03LogValue q11EdgeS002G027082F03LogK_exact q11EdgeS002G027082F03LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G027082F03LogArgument = N3.frac (879803278166385724880203421188409838060296121) (25342624660862329788976982382332178025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25342624660862329788976982382332178025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25342624660862329788976982382332178024999999 rfl
  have hInt7 : (0 : Int) * 25342624660862329788976982382332178025000000 < (879803278166385724880203421188409838060296121 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 879803278166385724880203421188409838060296120 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G027082F03LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G027082F03LogPositive.lo = N3.frac (3900199287277) (1099511627776) := rfl
  have hBridge10 : q11EdgeS002G027082F03LogPositive.hi = N3.frac (3900199287279) (1099511627776) := rfl
  have hBridge11 : q11EdgeS002G027082F03LogValue.lo = N3.frac (3900199287277) (1099511627776) := rfl
  have hBridge12 : q11EdgeS002G027082F03LogValue.hi = N3.frac (3900199287279) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3900199287277 : Int) * 1099511627776 = (3900199287277 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS002G027082F03LogPositive.lo = q11EdgeS002G027082F03LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (3900199287279 : Int) * 1099511627776 = (3900199287279 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS002G027082F03LogPositive.hi = q11EdgeS002G027082F03LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G027082F03AtanMagnitude : Rat := ((9882127280707105510663 : Rat) / 315404825850000000000)
def q11EdgeS002G027082F03AtanReduced : Rat := ((315404825850000000000 : Rat) / 9882127280707105510663)
def q11EdgeS002G027082F03AtanRatio : Rat := ((315404825850000000000 : Rat) / 9882127280707105510663)
def q11EdgeS002G027082F03AtanDown : Rat := ((17546387717 : Rat) / 549755813888)
def q11EdgeS002G027082F03AtanUp : Rat := ((35092775435 : Rat) / 1099511627776)
def q11EdgeS002G027082F03AtanIndex : Nat := 0
theorem q11EdgeS002G027082F03AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G027082F03AtanArgument = q11EdgeS002G027082F03AtanMagnitude := by
  have hBridge1 : q11EdgeS002G027082F03AtanArgument = N3.frac (9882127280707105510663) (315404825850000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (315404825850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 315404825849999999999 rfl
  have hInt5 : (0 : Int) * 315404825850000000000 ≤ (9882127280707105510663 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9882127280707105510663 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G027082F03AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G027082F03AtanMagnitude = N3.frac (9882127280707105510663) (315404825850000000000) := rfl
  have hInt8 : (315404825850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (315404825850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (9882127280707105510663 : Int) * 315404825850000000000 = (9882127280707105510663 : Int) * 315404825850000000000 := rfl
  have hBridge11 : q11EdgeS002G027082F03AtanArgument = q11EdgeS002G027082F03AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G027082F03AtanReduced_exact : q11AtanPArg082 q11EdgeS002G027082F03AtanMagnitude = q11EdgeS002G027082F03AtanReduced := by
  have hBridge1 : q11EdgeS002G027082F03AtanMagnitude = N3.frac (9882127280707105510663) (315404825850000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (315404825850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 315404825849999999999 rfl
  have hInt5 : (1 : Int) * 315404825850000000000 < (9882127280707105510663 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9566722454857105510662 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G027082F03AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (315404825850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (9882127280707105510663 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (9882127280707105510663 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 315404825850000000000 * (9882127280707105510663 : Int) = (315404825850000000000 : Int) * 1 * (9882127280707105510663 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G027082F03AtanMagnitude) = N3.frac (315404825850000000000) (9882127280707105510663) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G027082F03AtanReduced = N3.frac (315404825850000000000) (9882127280707105510663) := rfl
  have hInt14 : (9882127280707105510663 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9882127280707105510663 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (315404825850000000000 : Int) * 9882127280707105510663 = (315404825850000000000 : Int) * 9882127280707105510663 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G027082F03AtanMagnitude) = q11EdgeS002G027082F03AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G027082F03AtanIndex_exact : atIdx q11EdgeS002G027082F03AtanReduced = q11EdgeS002G027082F03AtanIndex := by
  have hBridge1 : q11EdgeS002G027082F03AtanReduced = N3.frac (315404825850000000000) (9882127280707105510663) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (9882127280707105510663 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9882127280707105510662 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (315404825850000000000 : Int) * 8 < (1 : Int) * 9882127280707105510663 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7358888673907105510662 rfl
  have hBridge13 : q11EdgeS002G027082F03AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS002G027082F03AtanIndex]
theorem q11EdgeS002G027082F03AtanRatio_exact : (q11EdgeS002G027082F03AtanReduced - (q11EdgeS002G027082F03AtanIndex : Rat) / 4) / (1 + q11EdgeS002G027082F03AtanReduced * ((q11EdgeS002G027082F03AtanIndex : Rat) / 4)) = q11EdgeS002G027082F03AtanRatio := by
  have hBridge1 : q11EdgeS002G027082F03AtanReduced = N3.frac (315404825850000000000) (9882127280707105510663) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS002G027082F03AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS002G027082F03AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS002G027082F03AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G027082F03AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (9882127280707105510663 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9882127280707105510663 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((315404825850000000000 : Int) * 1 - (0 : Int) * 9882127280707105510663) * (9882127280707105510663 : Int) = (315404825850000000000 : Int) * 9882127280707105510663 * 1 := rfl
  have hBridge16 : (q11EdgeS002G027082F03AtanReduced - ((q11EdgeS002G027082F03AtanIndex : Rat) / (4 : Rat))) = N3.frac (315404825850000000000) (9882127280707105510663) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (9882127280707105510663 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (315404825850000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 9882127280707105510663 * 1 := rfl
  have hBridge22 : (q11EdgeS002G027082F03AtanReduced * ((q11EdgeS002G027082F03AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G027082F03AtanReduced * ((q11EdgeS002G027082F03AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (9882127280707105510663 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (9882127280707105510663 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (315404825850000000000 : Int) * 1 * (9882127280707105510663 : Int) = (315404825850000000000 : Int) * 9882127280707105510663 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G027082F03AtanReduced - ((q11EdgeS002G027082F03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G027082F03AtanReduced * ((q11EdgeS002G027082F03AtanIndex : Rat) / (4 : Rat))))) = N3.frac (315404825850000000000) (9882127280707105510663) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G027082F03AtanRatio = N3.frac (315404825850000000000) (9882127280707105510663) := rfl
  have hInt35 : (9882127280707105510663 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (9882127280707105510663 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (315404825850000000000 : Int) * 9882127280707105510663 = (315404825850000000000 : Int) * 9882127280707105510663 := rfl
  have hBridge38 : ((q11EdgeS002G027082F03AtanReduced - ((q11EdgeS002G027082F03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G027082F03AtanReduced * ((q11EdgeS002G027082F03AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G027082F03AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G027082F03AtanDown_exact : rdn q11EdgeS002G027082F03AtanRatio = q11EdgeS002G027082F03AtanDown := by
  have hBridge1 : q11EdgeS002G027082F03AtanRatio = N3.frac (315404825850000000000) (9882127280707105510663) := rfl
  have hInt2 : 0 < (9882127280707105510663 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (35092775434 : Int) * 9882127280707105510663 ≤ (315404825850000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6679768395759448547258 rfl
  have hInt4 : (315404825850000000000 : Int) * 1099511627776 < ((35092775434 : Int)+1) * 9882127280707105510663 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3202358884947656963404 rfl
  have hBridge5 : (rdn q11EdgeS002G027082F03AtanRatio) = N3.frac (35092775434) 1099511627776 := root129_rdn_cert (35092775434 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G027082F03AtanDown = N3.frac (17546387717) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (35092775434 : Int) * 549755813888 = (17546387717 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G027082F03AtanRatio) = q11EdgeS002G027082F03AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G027082F03AtanUp_exact : rup q11EdgeS002G027082F03AtanRatio = q11EdgeS002G027082F03AtanUp := by
  have hBridge1 : q11EdgeS002G027082F03AtanRatio = N3.frac (315404825850000000000) (9882127280707105510663) := rfl
  have hInt2 : 0 < (9882127280707105510663 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((35092775435 : Int)-1) * 9882127280707105510663 < (315404825850000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6679768395759448547257 rfl
  have hInt4 : (315404825850000000000 : Int) * 1099511627776 ≤ (35092775435 : Int) * 9882127280707105510663 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3202358884947656963405 rfl
  have hBridge5 : (rup q11EdgeS002G027082F03AtanRatio) = N3.frac (35092775435) 1099511627776 := root129_rup_cert (35092775435 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G027082F03AtanUp = N3.frac (35092775435) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (35092775435 : Int) * 1099511627776 = (35092775435 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G027082F03AtanRatio) = q11EdgeS002G027082F03AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G027082F03AtanH0 : Rat := ((8734823716288149478672140330798010468430637931364190562540342162821519942870643559448400143797490604289674003692422549917 : Rat) / (3465 * 2 ^ 390))
def q11EdgeS002G027082F03AtanH1 : Rat := ((9631086874417774089491567092431492475378389030331834435781051688154269837957147645047092234650587 : Rat) / (3465 * 2 ^ 312))
def q11EdgeS002G027082F03AtanH2 : Rat := ((19117731229027985963440295292295142314005213265411760457633215665832877037 : Rat) / (3465 * 2 ^ 234))
def q11EdgeS002G027082F03AtanH3 : Rat := ((9035882523587925131579641810798044064763775624655 : Rat) / (693 * 2 ^ 156))
def q11EdgeS002G027082F03AtanH4 : Rat := ((3321775122442992634193183 : Rat) / (99 * 2 ^ 78))
def q11EdgeS002G027082F03AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G027082F03AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G027082F03AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G027082F03AtanP1 : Rat := ((307875721915288472089 : Rat) / (1 * 2 ^ 78))
def q11EdgeS002G027082F03AtanP2 : Rat := ((94787460144860038372531489477016132023921 : Rat) / (1 * 2 ^ 156))
def q11EdgeS002G027082F03AtanP3 : Rat := ((29182757720615418327216726046688511765953344285020355288840969 : Rat) / (1 * 2 ^ 234))
def q11EdgeS002G027082F03AtanP4 : Rat := ((8984662600713430206654018032377470649598286336480607045324137707800829787716214241 : Rat) / (1 * 2 ^ 312))
def q11EdgeS002G027082F03AtanP5 : Rat := ((2766159484359940543298961414455710806308840009185673299146908739586406569615858635563474714376272819449 : Rat) / (1 * 2 ^ 390))
def q11EdgeS002G027082F03AtanP6 : Rat := ((851633348180138806279605536021722727637559287968550183706810852206264091823182029355832081162573108477808129277095372858961 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS002G027082F03AtanH6_exact : hsum (-q11EdgeS002G027082F03AtanDown ^ 2) 6 0 = q11EdgeS002G027082F03AtanH6 := by
  have hBridge1 : q11EdgeS002G027082F03AtanDown = N3.frac (17546387717) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (17546387717 : Int) * (17546387717 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (307875721915288472089 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G027082F03AtanDown * q11EdgeS002G027082F03AtanDown) = N3.frac (307875721915288472089) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G027082F03AtanDown ^ 2) = (q11EdgeS002G027082F03AtanDown * q11EdgeS002G027082F03AtanDown) := pow_two q11EdgeS002G027082F03AtanDown
  have hBridge8 : (q11EdgeS002G027082F03AtanDown ^ 2) = N3.frac (307875721915288472089) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G027082F03AtanDown ^ 2)) = N3.frac (-307875721915288472089) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (307875721915288472089) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G027082F03AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G027082F03AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G027082F03AtanH5_exact : hsum (-q11EdgeS002G027082F03AtanDown ^ 2) 5 1 = q11EdgeS002G027082F03AtanH5 := by
  have hBridge1 : q11EdgeS002G027082F03AtanDown = N3.frac (17546387717) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (17546387717 : Int) * (17546387717 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (307875721915288472089 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G027082F03AtanDown * q11EdgeS002G027082F03AtanDown) = N3.frac (307875721915288472089) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G027082F03AtanDown ^ 2) = (q11EdgeS002G027082F03AtanDown * q11EdgeS002G027082F03AtanDown) := pow_two q11EdgeS002G027082F03AtanDown
  have hBridge8 : (q11EdgeS002G027082F03AtanDown ^ 2) = N3.frac (307875721915288472089) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G027082F03AtanDown ^ 2)) = N3.frac (-307875721915288472089) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (307875721915288472089) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G027082F03AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G027082F03AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-307875721915288472089 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G027082F03AtanDown ^ 2)) * q11EdgeS002G027082F03AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G027082F03AtanDown ^ 2)) * q11EdgeS002G027082F03AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G027082F03AtanDown ^ 2)) * q11EdgeS002G027082F03AtanH6)) = q11EdgeS002G027082F03AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G027082F03AtanDown ^ 2) 5 0 q11EdgeS002G027082F03AtanH6 q11EdgeS002G027082F03AtanH5 q11EdgeS002G027082F03AtanH6_exact hBridge33
private theorem root158SharedFracBridge_4a0f216c39d45d12 : q11EdgeS002G027082F03AtanH4 = N3.frac (3321775122442992634193183) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS002G027082F03AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G027082F03AtanH4_exact : hsum (-q11EdgeS002G027082F03AtanDown ^ 2) 4 2 = q11EdgeS002G027082F03AtanH4 := by
  have hBridge1 : q11EdgeS002G027082F03AtanDown = N3.frac (17546387717) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (17546387717 : Int) * (17546387717 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (307875721915288472089 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G027082F03AtanDown * q11EdgeS002G027082F03AtanDown) = N3.frac (307875721915288472089) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G027082F03AtanDown ^ 2) = (q11EdgeS002G027082F03AtanDown * q11EdgeS002G027082F03AtanDown) := pow_two q11EdgeS002G027082F03AtanDown
  have hBridge8 : (q11EdgeS002G027082F03AtanDown ^ 2) = N3.frac (307875721915288472089) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G027082F03AtanDown ^ 2)) = N3.frac (-307875721915288472089) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (307875721915288472089) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G027082F03AtanH4 = N3.frac (3321775122442992634193183) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_4a0f216c39d45d12
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G027082F03AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-307875721915288472089 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-307875721915288472089 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G027082F03AtanDown ^ 2)) * q11EdgeS002G027082F03AtanH5) = N3.frac (-307875721915288472089) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-307875721915288472089 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3321775122442992634193183 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G027082F03AtanDown ^ 2)) * q11EdgeS002G027082F03AtanH5)) = N3.frac (3321775122442992634193183) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3321775122442992634193183 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3321775122442992634193183 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G027082F03AtanDown ^ 2)) * q11EdgeS002G027082F03AtanH5)) = q11EdgeS002G027082F03AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G027082F03AtanDown ^ 2) 4 1 q11EdgeS002G027082F03AtanH5 q11EdgeS002G027082F03AtanH4 q11EdgeS002G027082F03AtanH5_exact hBridge33
private theorem root158SharedFracBridge_77aed79bfc0c4e8a : q11EdgeS002G027082F03AtanH3 = N3.frac (9035882523587925131579641810798044064763775624655) (((693 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS002G027082F03AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G027082F03AtanH3_exact : hsum (-q11EdgeS002G027082F03AtanDown ^ 2) 3 3 = q11EdgeS002G027082F03AtanH3 := by
  have hBridge1 : q11EdgeS002G027082F03AtanDown = N3.frac (17546387717) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (17546387717 : Int) * (17546387717 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (307875721915288472089 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G027082F03AtanDown * q11EdgeS002G027082F03AtanDown) = N3.frac (307875721915288472089) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G027082F03AtanDown ^ 2) = (q11EdgeS002G027082F03AtanDown * q11EdgeS002G027082F03AtanDown) := pow_two q11EdgeS002G027082F03AtanDown
  have hBridge8 : (q11EdgeS002G027082F03AtanDown ^ 2) = N3.frac (307875721915288472089) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G027082F03AtanDown ^ 2)) = N3.frac (-307875721915288472089) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (307875721915288472089) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G027082F03AtanH3 = N3.frac (9035882523587925131579641810798044064763775624655) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_77aed79bfc0c4e8a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G027082F03AtanH4 = N3.frac (3321775122442992634193183) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_4a0f216c39d45d12
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-307875721915288472089 : Int) * (3321775122442992634193183 : Int) * (((99 * 2 ^ 156 : Nat) : Int) : Int) = (-1022693913862382115094013090565302765329569287 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G027082F03AtanDown ^ 2)) * q11EdgeS002G027082F03AtanH4) = N3.frac (-1022693913862382115094013090565302765329569287) (((99 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 156 : Nat) : Int) + (-1022693913862382115094013090565302765329569287 : Int) * 7) * (((693 * 2 ^ 156 : Nat) : Int) : Int) = (9035882523587925131579641810798044064763775624655 : Int) * 7 * ((99 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G027082F03AtanDown ^ 2)) * q11EdgeS002G027082F03AtanH4)) = N3.frac (9035882523587925131579641810798044064763775624655) (((693 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (9035882523587925131579641810798044064763775624655 : Int) * ((693 * 2 ^ 156 : Nat) : Int) = (9035882523587925131579641810798044064763775624655 : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G027082F03AtanDown ^ 2)) * q11EdgeS002G027082F03AtanH4)) = q11EdgeS002G027082F03AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G027082F03AtanDown ^ 2) 3 2 q11EdgeS002G027082F03AtanH4 q11EdgeS002G027082F03AtanH3 q11EdgeS002G027082F03AtanH4_exact hBridge33
private theorem root158SharedFracBridge_8579f0faa15b22af : q11EdgeS002G027082F03AtanH2 = N3.frac (19117731229027985963440295292295142314005213265411760457633215665832877037) (((3465 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS002G027082F03AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G027082F03AtanH2_exact : hsum (-q11EdgeS002G027082F03AtanDown ^ 2) 2 4 = q11EdgeS002G027082F03AtanH2 := by
  have hBridge1 : q11EdgeS002G027082F03AtanDown = N3.frac (17546387717) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (17546387717 : Int) * (17546387717 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (307875721915288472089 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G027082F03AtanDown * q11EdgeS002G027082F03AtanDown) = N3.frac (307875721915288472089) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G027082F03AtanDown ^ 2) = (q11EdgeS002G027082F03AtanDown * q11EdgeS002G027082F03AtanDown) := pow_two q11EdgeS002G027082F03AtanDown
  have hBridge8 : (q11EdgeS002G027082F03AtanDown ^ 2) = N3.frac (307875721915288472089) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G027082F03AtanDown ^ 2)) = N3.frac (-307875721915288472089) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (307875721915288472089) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G027082F03AtanH2 = N3.frac (19117731229027985963440295292295142314005213265411760457633215665832877037) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_8579f0faa15b22af
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G027082F03AtanH3 = N3.frac (9035882523587925131579641810798044064763775624655) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_77aed79bfc0c4e8a
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-307875721915288472089 : Int) * (9035882523587925131579641810798044064763775624655 : Int) * (((693 * 2 ^ 234 : Nat) : Int) : Int) = (-2781928855091371065769591587354448037852161088910214655460296507754295 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G027082F03AtanDown ^ 2)) * q11EdgeS002G027082F03AtanH3) = N3.frac (-2781928855091371065769591587354448037852161088910214655460296507754295) (((693 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 234 : Nat) : Int) + (-2781928855091371065769591587354448037852161088910214655460296507754295 : Int) * 5) * (((3465 * 2 ^ 234 : Nat) : Int) : Int) = (19117731229027985963440295292295142314005213265411760457633215665832877037 : Int) * 5 * ((693 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G027082F03AtanDown ^ 2)) * q11EdgeS002G027082F03AtanH3)) = N3.frac (19117731229027985963440295292295142314005213265411760457633215665832877037) (((3465 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (19117731229027985963440295292295142314005213265411760457633215665832877037 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) = (19117731229027985963440295292295142314005213265411760457633215665832877037 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G027082F03AtanDown ^ 2)) * q11EdgeS002G027082F03AtanH3)) = q11EdgeS002G027082F03AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G027082F03AtanDown ^ 2) 2 3 q11EdgeS002G027082F03AtanH3 q11EdgeS002G027082F03AtanH2 q11EdgeS002G027082F03AtanH3_exact hBridge33
private theorem root158SharedFracBridge_e60f6b7f4089f0d7 : q11EdgeS002G027082F03AtanH1 = N3.frac (9631086874417774089491567092431492475378389030331834435781051688154269837957147645047092234650587) (((3465 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS002G027082F03AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G027082F03AtanH1_exact : hsum (-q11EdgeS002G027082F03AtanDown ^ 2) 1 5 = q11EdgeS002G027082F03AtanH1 := by
  have hBridge1 : q11EdgeS002G027082F03AtanDown = N3.frac (17546387717) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (17546387717 : Int) * (17546387717 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (307875721915288472089 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G027082F03AtanDown * q11EdgeS002G027082F03AtanDown) = N3.frac (307875721915288472089) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G027082F03AtanDown ^ 2) = (q11EdgeS002G027082F03AtanDown * q11EdgeS002G027082F03AtanDown) := pow_two q11EdgeS002G027082F03AtanDown
  have hBridge8 : (q11EdgeS002G027082F03AtanDown ^ 2) = N3.frac (307875721915288472089) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G027082F03AtanDown ^ 2)) = N3.frac (-307875721915288472089) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (307875721915288472089) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G027082F03AtanH1 = N3.frac (9631086874417774089491567092431492475378389030331834435781051688154269837957147645047092234650587) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_e60f6b7f4089f0d7
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G027082F03AtanH2 = N3.frac (19117731229027985963440295292295142314005213265411760457633215665832877037) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_8579f0faa15b22af
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-307875721915288472089 : Int) * (19117731229027985963440295292295142314005213265411760457633215665832877037 : Int) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (-5885885303519446314097245950666479176781763894470053628452440887385565467226711501818743520293 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G027082F03AtanDown ^ 2)) * q11EdgeS002G027082F03AtanH2) = N3.frac (-5885885303519446314097245950666479176781763894470053628452440887385565467226711501818743520293) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) + (-5885885303519446314097245950666479176781763894470053628452440887385565467226711501818743520293 : Int) * 3) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (9631086874417774089491567092431492475378389030331834435781051688154269837957147645047092234650587 : Int) * 3 * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G027082F03AtanDown ^ 2)) * q11EdgeS002G027082F03AtanH2)) = N3.frac (9631086874417774089491567092431492475378389030331834435781051688154269837957147645047092234650587) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (9631086874417774089491567092431492475378389030331834435781051688154269837957147645047092234650587 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) = (9631086874417774089491567092431492475378389030331834435781051688154269837957147645047092234650587 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G027082F03AtanDown ^ 2)) * q11EdgeS002G027082F03AtanH2)) = q11EdgeS002G027082F03AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G027082F03AtanDown ^ 2) 1 4 q11EdgeS002G027082F03AtanH2 q11EdgeS002G027082F03AtanH1 q11EdgeS002G027082F03AtanH2_exact hBridge33
private theorem root158SharedFracBridge_b326362dbe3fc5c3 : q11EdgeS002G027082F03AtanH0 = N3.frac (8734823716288149478672140330798010468430637931364190562540342162821519942870643559448400143797490604289674003692422549917) (((3465 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS002G027082F03AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G027082F03AtanH0_exact : hsum (-q11EdgeS002G027082F03AtanDown ^ 2) 0 6 = q11EdgeS002G027082F03AtanH0 := by
  have hBridge1 : q11EdgeS002G027082F03AtanDown = N3.frac (17546387717) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (17546387717 : Int) * (17546387717 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (307875721915288472089 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G027082F03AtanDown * q11EdgeS002G027082F03AtanDown) = N3.frac (307875721915288472089) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G027082F03AtanDown ^ 2) = (q11EdgeS002G027082F03AtanDown * q11EdgeS002G027082F03AtanDown) := pow_two q11EdgeS002G027082F03AtanDown
  have hBridge8 : (q11EdgeS002G027082F03AtanDown ^ 2) = N3.frac (307875721915288472089) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G027082F03AtanDown ^ 2)) = N3.frac (-307875721915288472089) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (307875721915288472089) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G027082F03AtanH0 = N3.frac (8734823716288149478672140330798010468430637931364190562540342162821519942870643559448400143797490604289674003692422549917) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_b326362dbe3fc5c3
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G027082F03AtanH1 = N3.frac (9631086874417774089491567092431492475378389030331834435781051688154269837957147645047092234650587) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_e60f6b7f4089f0d7
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-307875721915288472089 : Int) * (9631086874417774089491567092431492475378389030331834435781051688154269837957147645047092234650587 : Int) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (-2965177824290231442859601809837328983845049254226890543871382504011317176577865738827540885788288215603819438016966243 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G027082F03AtanDown ^ 2)) * q11EdgeS002G027082F03AtanH1) = N3.frac (-2965177824290231442859601809837328983845049254226890543871382504011317176577865738827540885788288215603819438016966243) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) + (-2965177824290231442859601809837328983845049254226890543871382504011317176577865738827540885788288215603819438016966243 : Int) * 1) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (8734823716288149478672140330798010468430637931364190562540342162821519942870643559448400143797490604289674003692422549917 : Int) * 1 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G027082F03AtanDown ^ 2)) * q11EdgeS002G027082F03AtanH1)) = N3.frac (8734823716288149478672140330798010468430637931364190562540342162821519942870643559448400143797490604289674003692422549917) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8734823716288149478672140330798010468430637931364190562540342162821519942870643559448400143797490604289674003692422549917 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) = (8734823716288149478672140330798010468430637931364190562540342162821519942870643559448400143797490604289674003692422549917 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G027082F03AtanDown ^ 2)) * q11EdgeS002G027082F03AtanH1)) = q11EdgeS002G027082F03AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G027082F03AtanDown ^ 2) 0 5 q11EdgeS002G027082F03AtanH1 q11EdgeS002G027082F03AtanH0 q11EdgeS002G027082F03AtanH1_exact hBridge33
theorem q11EdgeS002G027082F03AtanP0_exact : (q11EdgeS002G027082F03AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G027082F03AtanP0 := by
  have hBridge1 : q11EdgeS002G027082F03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G027082F03AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_9e59c2c0fcc88305 : q11EdgeS002G027082F03AtanP1 = N3.frac (307875721915288472089) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS002G027082F03AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G027082F03AtanP1_exact : (q11EdgeS002G027082F03AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G027082F03AtanP1 := by
  have hBridge1 : q11EdgeS002G027082F03AtanP1 = N3.frac (307875721915288472089) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_9e59c2c0fcc88305
  have hBridge2 : q11EdgeS002G027082F03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G027082F03AtanDown = N3.frac (17546387717) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (17546387717 : Int) * (17546387717 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (307875721915288472089 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G027082F03AtanDown * q11EdgeS002G027082F03AtanDown) = N3.frac (307875721915288472089) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G027082F03AtanDown ^ 2) = (q11EdgeS002G027082F03AtanDown * q11EdgeS002G027082F03AtanDown) := pow_two q11EdgeS002G027082F03AtanDown
  have hBridge10 : (q11EdgeS002G027082F03AtanDown ^ 2) = N3.frac (307875721915288472089) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (307875721915288472089 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (307875721915288472089 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G027082F03AtanP0 * (q11EdgeS002G027082F03AtanDown ^ 2)) = N3.frac (307875721915288472089) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (307875721915288472089 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (307875721915288472089 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G027082F03AtanP0 * (q11EdgeS002G027082F03AtanDown ^ 2)) = q11EdgeS002G027082F03AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G027082F03AtanDown ^ 2) 0 q11EdgeS002G027082F03AtanP0 q11EdgeS002G027082F03AtanP1 q11EdgeS002G027082F03AtanP0_exact hBridge19
private theorem root158SharedFracBridge_a66f1f49e0b527ed : q11EdgeS002G027082F03AtanP2 = N3.frac (94787460144860038372531489477016132023921) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS002G027082F03AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G027082F03AtanP2_exact : (q11EdgeS002G027082F03AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G027082F03AtanP2 := by
  have hBridge1 : q11EdgeS002G027082F03AtanP2 = N3.frac (94787460144860038372531489477016132023921) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_a66f1f49e0b527ed
  have hBridge2 : q11EdgeS002G027082F03AtanP1 = N3.frac (307875721915288472089) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_9e59c2c0fcc88305
  have hBridge3 : q11EdgeS002G027082F03AtanDown = N3.frac (17546387717) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (17546387717 : Int) * (17546387717 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (307875721915288472089 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G027082F03AtanDown * q11EdgeS002G027082F03AtanDown) = N3.frac (307875721915288472089) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G027082F03AtanDown ^ 2) = (q11EdgeS002G027082F03AtanDown * q11EdgeS002G027082F03AtanDown) := pow_two q11EdgeS002G027082F03AtanDown
  have hBridge10 : (q11EdgeS002G027082F03AtanDown ^ 2) = N3.frac (307875721915288472089) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (307875721915288472089 : Int) * (307875721915288472089 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (94787460144860038372531489477016132023921 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G027082F03AtanP1 * (q11EdgeS002G027082F03AtanDown ^ 2)) = N3.frac (94787460144860038372531489477016132023921) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (94787460144860038372531489477016132023921 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (94787460144860038372531489477016132023921 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G027082F03AtanP1 * (q11EdgeS002G027082F03AtanDown ^ 2)) = q11EdgeS002G027082F03AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G027082F03AtanDown ^ 2) 1 q11EdgeS002G027082F03AtanP1 q11EdgeS002G027082F03AtanP2 q11EdgeS002G027082F03AtanP1_exact hBridge19
private theorem root158SharedFracBridge_303bc9ce8e3e8d8e : q11EdgeS002G027082F03AtanP3 = N3.frac (29182757720615418327216726046688511765953344285020355288840969) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS002G027082F03AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G027082F03AtanP3_exact : (q11EdgeS002G027082F03AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G027082F03AtanP3 := by
  have hBridge1 : q11EdgeS002G027082F03AtanP3 = N3.frac (29182757720615418327216726046688511765953344285020355288840969) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_303bc9ce8e3e8d8e
  have hBridge2 : q11EdgeS002G027082F03AtanP2 = N3.frac (94787460144860038372531489477016132023921) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_a66f1f49e0b527ed
  have hBridge3 : q11EdgeS002G027082F03AtanDown = N3.frac (17546387717) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (17546387717 : Int) * (17546387717 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (307875721915288472089 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G027082F03AtanDown * q11EdgeS002G027082F03AtanDown) = N3.frac (307875721915288472089) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G027082F03AtanDown ^ 2) = (q11EdgeS002G027082F03AtanDown * q11EdgeS002G027082F03AtanDown) := pow_two q11EdgeS002G027082F03AtanDown
  have hBridge10 : (q11EdgeS002G027082F03AtanDown ^ 2) = N3.frac (307875721915288472089) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (94787460144860038372531489477016132023921 : Int) * (307875721915288472089 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (29182757720615418327216726046688511765953344285020355288840969 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G027082F03AtanP2 * (q11EdgeS002G027082F03AtanDown ^ 2)) = N3.frac (29182757720615418327216726046688511765953344285020355288840969) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (29182757720615418327216726046688511765953344285020355288840969 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (29182757720615418327216726046688511765953344285020355288840969 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G027082F03AtanP2 * (q11EdgeS002G027082F03AtanDown ^ 2)) = q11EdgeS002G027082F03AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G027082F03AtanDown ^ 2) 2 q11EdgeS002G027082F03AtanP2 q11EdgeS002G027082F03AtanP3 q11EdgeS002G027082F03AtanP2_exact hBridge19
private theorem root158SharedFracBridge_7dd761a0b014820d : q11EdgeS002G027082F03AtanP4 = N3.frac (8984662600713430206654018032377470649598286336480607045324137707800829787716214241) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS002G027082F03AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G027082F03AtanP4_exact : (q11EdgeS002G027082F03AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G027082F03AtanP4 := by
  have hBridge1 : q11EdgeS002G027082F03AtanP4 = N3.frac (8984662600713430206654018032377470649598286336480607045324137707800829787716214241) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_7dd761a0b014820d
  have hBridge2 : q11EdgeS002G027082F03AtanP3 = N3.frac (29182757720615418327216726046688511765953344285020355288840969) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_303bc9ce8e3e8d8e
  have hBridge3 : q11EdgeS002G027082F03AtanDown = N3.frac (17546387717) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (17546387717 : Int) * (17546387717 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (307875721915288472089 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G027082F03AtanDown * q11EdgeS002G027082F03AtanDown) = N3.frac (307875721915288472089) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G027082F03AtanDown ^ 2) = (q11EdgeS002G027082F03AtanDown * q11EdgeS002G027082F03AtanDown) := pow_two q11EdgeS002G027082F03AtanDown
  have hBridge10 : (q11EdgeS002G027082F03AtanDown ^ 2) = N3.frac (307875721915288472089) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (29182757720615418327216726046688511765953344285020355288840969 : Int) * (307875721915288472089 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (8984662600713430206654018032377470649598286336480607045324137707800829787716214241 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G027082F03AtanP3 * (q11EdgeS002G027082F03AtanDown ^ 2)) = N3.frac (8984662600713430206654018032377470649598286336480607045324137707800829787716214241) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (8984662600713430206654018032377470649598286336480607045324137707800829787716214241 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (8984662600713430206654018032377470649598286336480607045324137707800829787716214241 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G027082F03AtanP3 * (q11EdgeS002G027082F03AtanDown ^ 2)) = q11EdgeS002G027082F03AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G027082F03AtanDown ^ 2) 3 q11EdgeS002G027082F03AtanP3 q11EdgeS002G027082F03AtanP4 q11EdgeS002G027082F03AtanP3_exact hBridge19
private theorem root158SharedFracBridge_d7ffca3e1a3baefa : q11EdgeS002G027082F03AtanP5 = N3.frac (2766159484359940543298961414455710806308840009185673299146908739586406569615858635563474714376272819449) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS002G027082F03AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G027082F03AtanP5_exact : (q11EdgeS002G027082F03AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G027082F03AtanP5 := by
  have hBridge1 : q11EdgeS002G027082F03AtanP5 = N3.frac (2766159484359940543298961414455710806308840009185673299146908739586406569615858635563474714376272819449) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_d7ffca3e1a3baefa
  have hBridge2 : q11EdgeS002G027082F03AtanP4 = N3.frac (8984662600713430206654018032377470649598286336480607045324137707800829787716214241) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_7dd761a0b014820d
  have hBridge3 : q11EdgeS002G027082F03AtanDown = N3.frac (17546387717) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (17546387717 : Int) * (17546387717 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (307875721915288472089 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G027082F03AtanDown * q11EdgeS002G027082F03AtanDown) = N3.frac (307875721915288472089) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G027082F03AtanDown ^ 2) = (q11EdgeS002G027082F03AtanDown * q11EdgeS002G027082F03AtanDown) := pow_two q11EdgeS002G027082F03AtanDown
  have hBridge10 : (q11EdgeS002G027082F03AtanDown ^ 2) = N3.frac (307875721915288472089) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (8984662600713430206654018032377470649598286336480607045324137707800829787716214241 : Int) * (307875721915288472089 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (2766159484359940543298961414455710806308840009185673299146908739586406569615858635563474714376272819449 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G027082F03AtanP4 * (q11EdgeS002G027082F03AtanDown ^ 2)) = N3.frac (2766159484359940543298961414455710806308840009185673299146908739586406569615858635563474714376272819449) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2766159484359940543298961414455710806308840009185673299146908739586406569615858635563474714376272819449 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (2766159484359940543298961414455710806308840009185673299146908739586406569615858635563474714376272819449 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G027082F03AtanP4 * (q11EdgeS002G027082F03AtanDown ^ 2)) = q11EdgeS002G027082F03AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G027082F03AtanDown ^ 2) 4 q11EdgeS002G027082F03AtanP4 q11EdgeS002G027082F03AtanP5 q11EdgeS002G027082F03AtanP4_exact hBridge19
private theorem root158SharedFracBridge_8a2750793d4df0c5 : q11EdgeS002G027082F03AtanP6 = N3.frac (851633348180138806279605536021722727637559287968550183706810852206264091823182029355832081162573108477808129277095372858961) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS002G027082F03AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G027082F03AtanP6_exact : (q11EdgeS002G027082F03AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G027082F03AtanP6 := by
  have hBridge1 : q11EdgeS002G027082F03AtanP6 = N3.frac (851633348180138806279605536021722727637559287968550183706810852206264091823182029355832081162573108477808129277095372858961) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_8a2750793d4df0c5
  have hBridge2 : q11EdgeS002G027082F03AtanP5 = N3.frac (2766159484359940543298961414455710806308840009185673299146908739586406569615858635563474714376272819449) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_d7ffca3e1a3baefa
  have hBridge3 : q11EdgeS002G027082F03AtanDown = N3.frac (17546387717) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (17546387717 : Int) * (17546387717 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (307875721915288472089 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G027082F03AtanDown * q11EdgeS002G027082F03AtanDown) = N3.frac (307875721915288472089) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G027082F03AtanDown ^ 2) = (q11EdgeS002G027082F03AtanDown * q11EdgeS002G027082F03AtanDown) := pow_two q11EdgeS002G027082F03AtanDown
  have hBridge10 : (q11EdgeS002G027082F03AtanDown ^ 2) = N3.frac (307875721915288472089) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2766159484359940543298961414455710806308840009185673299146908739586406569615858635563474714376272819449 : Int) * (307875721915288472089 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (851633348180138806279605536021722727637559287968550183706810852206264091823182029355832081162573108477808129277095372858961 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G027082F03AtanP5 * (q11EdgeS002G027082F03AtanDown ^ 2)) = N3.frac (851633348180138806279605536021722727637559287968550183706810852206264091823182029355832081162573108477808129277095372858961) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (851633348180138806279605536021722727637559287968550183706810852206264091823182029355832081162573108477808129277095372858961 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (851633348180138806279605536021722727637559287968550183706810852206264091823182029355832081162573108477808129277095372858961 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G027082F03AtanP5 * (q11EdgeS002G027082F03AtanDown ^ 2)) = q11EdgeS002G027082F03AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G027082F03AtanDown ^ 2) 5 q11EdgeS002G027082F03AtanP5 q11EdgeS002G027082F03AtanP6 q11EdgeS002G027082F03AtanP5_exact hBridge19
def q11EdgeS002G027082F03AtanSeries : QI := ⟨((602177993571378109815595710729257152831679910269748443332678607131961899852869963321991984692000185520667340478329573761540923171143533146317347653960200003 : Rat) / (45045 * 2 ^ 507)), ((602177993588543535144857355770132494980102260504888677920055004660579684991581046378491206889572574004435020302306606655055434037716130600278186582825898173 : Rat) / (45045 * 2 ^ 507))⟩
def q11EdgeS002G027082F03AtanShifted : QI := ⟨((602177993571378109815595710729257152831679910269748443332678607131961899852869963321991984692000185520667340478329573761540923171143533146317347653960200003 : Rat) / (45045 * 2 ^ 507)), ((602177993588543535144857355770132494980102260504888677920055004660579684991581046378491206889572574004435020302306606655055434037716130600278186582825898173 : Rat) / (45045 * 2 ^ 507))⟩
def q11EdgeS002G027082F03AtanPositive : QI := ⟨((553977573754136896805201387174560118291655955149230524371648910016639142463013402346811760066342987745256639804362208446312674746527499227920811491962456328023160882132471 : Rat) / (859165191650390625 * 2 ^ 507)), ((553977573754464301312335435029895194373707396215343876670896642708319747232563096279327267653534826396753269455653522736534575551160624556539268549426592813871698278681097 : Rat) / (859165191650390625 * 2 ^ 507))⟩
def q11EdgeS002G027082F03AtanValue : QI := ⟨((1692027959513 : Rat) / 1099511627776), ((1692027959515 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_69be5894fcf81c3d : q11EdgeS002G027082F03AtanSeries.lo = N3.frac (602177993571378109815595710729257152831679910269748443332678607131961899852869963321991984692000185520667340478329573761540923171143533146317347653960200003) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G027082F03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_957bace8a0e70b83 : q11EdgeS002G027082F03AtanSeries.hi = N3.frac (602177993588543535144857355770132494980102260504888677920055004660579684991581046378491206889572574004435020302306606655055434037716130600278186582825898173) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G027082F03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G027082F03AtanSeries_exact : atser q11EdgeS002G027082F03AtanRatio = q11EdgeS002G027082F03AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G027082F03AtanRatio q11EdgeS002G027082F03AtanDown q11EdgeS002G027082F03AtanUp q11EdgeS002G027082F03AtanH0 q11EdgeS002G027082F03AtanP6 q11EdgeS002G027082F03AtanSeries
    q11EdgeS002G027082F03AtanDown_exact q11EdgeS002G027082F03AtanUp_exact q11EdgeS002G027082F03AtanH0_exact q11EdgeS002G027082F03AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G027082F03AtanDown = N3.frac (17546387717) (549755813888) := rfl
  have hBridge5 : q11EdgeS002G027082F03AtanUp = N3.frac (35092775435) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G027082F03AtanH0 = N3.frac (8734823716288149478672140330798010468430637931364190562540342162821519942870643559448400143797490604289674003692422549917) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_b326362dbe3fc5c3
  have hBridge7 : q11EdgeS002G027082F03AtanP6 = N3.frac (851633348180138806279605536021722727637559287968550183706810852206264091823182029355832081162573108477808129277095372858961) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_8a2750793d4df0c5
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt10 : (0 : Int) * 549755813888 ≤ (17546387717 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 17546387717 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS002G027082F03AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (17546387717 : Int) * (8734823716288149478672140330798010468430637931364190562540342162821519942870643559448400143797490604289674003692422549917 : Int) * (((3465 * 2 ^ 429 : Nat) : Int) : Int) = (153264603565638678845232796570414527691308761665362922340205180042708731588856001871390567578429322874531243448322935675837468169489 : Int) * 549755813888 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G027082F03AtanDown * q11EdgeS002G027082F03AtanH0) = N3.frac (153264603565638678845232796570414527691308761665362922340205180042708731588856001871390567578429322874531243448322935675837468169489) (((3465 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (17546387717 : Int) * (851633348180138806279605536021722727637559287968550183706810852206264091823182029355832081162573108477808129277095372858961 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (14943088919895571853859513044856756713399406718270634825691279466394294611224441295744305451225519870709521126630374339770008463782037 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS002G027082F03AtanDown * q11EdgeS002G027082F03AtanP6) = N3.frac (14943088919895571853859513044856756713399406718270634825691279466394294611224441295744305451225519870709521126630374339770008463782037) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (14943088919895571853859513044856756713399406718270634825691279466394294611224441295744305451225519870709521126630374339770008463782037 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (14943088919895571853859513044856756713399406718270634825691279466394294611224441295744305451225519870709521126630374339770008463782037 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS002G027082F03AtanDown * q11EdgeS002G027082F03AtanP6) / (13 : Rat)) = N3.frac (14943088919895571853859513044856756713399406718270634825691279466394294611224441295744305451225519870709521126630374339770008463782037) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((153264603565638678845232796570414527691308761665362922340205180042708731588856001871390567578429322874531243448322935675837468169489 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (14943088919895571853859513044856756713399406718270634825691279466394294611224441295744305451225519870709521126630374339770008463782037 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (602177993571378109815595710729257152831679910269748443332678607131961899852869963321991984692000185520667340478329573761540923171143533146317347653960200003 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS002G027082F03AtanDown * q11EdgeS002G027082F03AtanH0) - ((q11EdgeS002G027082F03AtanDown * q11EdgeS002G027082F03AtanP6) / (13 : Rat))) = N3.frac (602177993571378109815595710729257152831679910269748443332678607131961899852869963321991984692000185520667340478329573761540923171143533146317347653960200003) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((153264603565638678845232796570414527691308761665362922340205180042708731588856001871390567578429322874531243448322935675837468169489 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (14943088919895571853859513044856756713399406718270634825691279466394294611224441295744305451225519870709521126630374339770008463782037 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (602177993571378109919151316944133465778926335670605767356536495689577399194910530024104446347785563700175377255322426465557904578692027320923506307969716413 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS002G027082F03AtanDown * q11EdgeS002G027082F03AtanH0) + ((q11EdgeS002G027082F03AtanDown * q11EdgeS002G027082F03AtanP6) / (13 : Rat))) = N3.frac (602177993571378109919151316944133465778926335670605767356536495689577399194910530024104446347785563700175377255322426465557904578692027320923506307969716413) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((35092775435 : Int) * 549755813888 - (17546387717 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge43 : (q11EdgeS002G027082F03AtanUp - q11EdgeS002G027082F03AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((602177993571378109919151316944133465778926335670605767356536495689577399194910530024104446347785563700175377255322426465557904578692027320923506307969716413 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 507 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (602177993588543535144857355770132494980102260504888677920055004660579684991581046378491206889572574004435020302306606655055434037716130600278186582825898173 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS002G027082F03AtanDown * q11EdgeS002G027082F03AtanH0) + ((q11EdgeS002G027082F03AtanDown * q11EdgeS002G027082F03AtanP6) / (13 : Rat))) + (q11EdgeS002G027082F03AtanUp - q11EdgeS002G027082F03AtanDown)) = N3.frac (602177993588543535144857355770132494980102260504888677920055004660579684991581046378491206889572574004435020302306606655055434037716130600278186582825898173) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS002G027082F03AtanSeries.lo = N3.frac (602177993571378109815595710729257152831679910269748443332678607131961899852869963321991984692000185520667340478329573761540923171143533146317347653960200003) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_69be5894fcf81c3d
  have hBridge52 : q11EdgeS002G027082F03AtanSeries.hi = N3.frac (602177993588543535144857355770132494980102260504888677920055004660579684991581046378491206889572574004435020302306606655055434037716130600278186582825898173) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_957bace8a0e70b83
  have hInt53 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (602177993571378109815595710729257152831679910269748443332678607131961899852869963321991984692000185520667340478329573761540923171143533146317347653960200003 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (602177993571378109815595710729257152831679910269748443332678607131961899852869963321991984692000185520667340478329573761540923171143533146317347653960200003 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS002G027082F03AtanDown * q11EdgeS002G027082F03AtanH0) - ((q11EdgeS002G027082F03AtanDown * q11EdgeS002G027082F03AtanP6) / (13 : Rat))) = q11EdgeS002G027082F03AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (602177993588543535144857355770132494980102260504888677920055004660579684991581046378491206889572574004435020302306606655055434037716130600278186582825898173 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (602177993588543535144857355770132494980102260504888677920055004660579684991581046378491206889572574004435020302306606655055434037716130600278186582825898173 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS002G027082F03AtanDown * q11EdgeS002G027082F03AtanH0) + ((q11EdgeS002G027082F03AtanDown * q11EdgeS002G027082F03AtanP6) / (13 : Rat))) + (q11EdgeS002G027082F03AtanUp - q11EdgeS002G027082F03AtanDown)) = q11EdgeS002G027082F03AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_dc435642f8b03cf7 : q11EdgeS002G027082F03AtanShifted.lo = N3.frac (602177993571378109815595710729257152831679910269748443332678607131961899852869963321991984692000185520667340478329573761540923171143533146317347653960200003) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G027082F03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_b3a9c94638542e3e : q11EdgeS002G027082F03AtanShifted.hi = N3.frac (602177993588543535144857355770132494980102260504888677920055004660579684991581046378491206889572574004435020302306606655055434037716130600278186582825898173) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G027082F03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G027082F03AtanShifted_exact : atanS q11EdgeS002G027082F03AtanReduced = q11EdgeS002G027082F03AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G027082F03AtanReduced q11EdgeS002G027082F03AtanRatio q11EdgeS002G027082F03AtanIndex q11EdgeS002G027082F03AtanSeries q11EdgeS002G027082F03AtanShifted
    q11EdgeS002G027082F03AtanIndex_exact q11EdgeS002G027082F03AtanRatio_exact q11EdgeS002G027082F03AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G027082F03AtanSeries.lo = N3.frac (602177993571378109815595710729257152831679910269748443332678607131961899852869963321991984692000185520667340478329573761540923171143533146317347653960200003) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_69be5894fcf81c3d
  have hBridge5 : q11EdgeS002G027082F03AtanSeries.hi = N3.frac (602177993588543535144857355770132494980102260504888677920055004660579684991581046378491206889572574004435020302306606655055434037716130600278186582825898173) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_957bace8a0e70b83
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (602177993571378109815595710729257152831679910269748443332678607131961899852869963321991984692000185520667340478329573761540923171143533146317347653960200003 : Int) * 1) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (602177993571378109815595710729257152831679910269748443332678607131961899852869963321991984692000185520667340478329573761540923171143533146317347653960200003 : Int) * 1 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS002G027082F03AtanSeries.lo) = N3.frac (602177993571378109815595710729257152831679910269748443332678607131961899852869963321991984692000185520667340478329573761540923171143533146317347653960200003) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (602177993588543535144857355770132494980102260504888677920055004660579684991581046378491206889572574004435020302306606655055434037716130600278186582825898173 : Int) * 1) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (602177993588543535144857355770132494980102260504888677920055004660579684991581046378491206889572574004435020302306606655055434037716130600278186582825898173 : Int) * 1 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS002G027082F03AtanSeries.hi) = N3.frac (602177993588543535144857355770132494980102260504888677920055004660579684991581046378491206889572574004435020302306606655055434037716130600278186582825898173) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS002G027082F03AtanShifted.lo = N3.frac (602177993571378109815595710729257152831679910269748443332678607131961899852869963321991984692000185520667340478329573761540923171143533146317347653960200003) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_dc435642f8b03cf7
  have hBridge17 : q11EdgeS002G027082F03AtanShifted.hi = N3.frac (602177993588543535144857355770132494980102260504888677920055004660579684991581046378491206889572574004435020302306606655055434037716130600278186582825898173) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_b3a9c94638542e3e
  have hInt18 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (602177993571378109815595710729257152831679910269748443332678607131961899852869963321991984692000185520667340478329573761540923171143533146317347653960200003 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (602177993571378109815595710729257152831679910269748443332678607131961899852869963321991984692000185520667340478329573761540923171143533146317347653960200003 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS002G027082F03AtanSeries.lo) = q11EdgeS002G027082F03AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (602177993588543535144857355770132494980102260504888677920055004660579684991581046378491206889572574004435020302306606655055434037716130600278186582825898173 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (602177993588543535144857355770132494980102260504888677920055004660579684991581046378491206889572574004435020302306606655055434037716130600278186582825898173 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS002G027082F03AtanSeries.hi) = q11EdgeS002G027082F03AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS002G027082F03AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_73d071a446324130 : q11EdgeS002G027082F03AtanPositive.lo = N3.frac (553977573754136896805201387174560118291655955149230524371648910016639142463013402346811760066342987745256639804362208446312674746527499227920811491962456328023160882132471) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G027082F03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_af47d8125150116d : q11EdgeS002G027082F03AtanPositive.hi = N3.frac (553977573754464301312335435029895194373707396215343876670896642708319747232563096279327267653534826396753269455653522736534575551160624556539268549426592813871698278681097) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G027082F03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G027082F03AtanPositive_exact : atanP q11EdgeS002G027082F03AtanMagnitude = q11EdgeS002G027082F03AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G027082F03AtanMagnitude q11EdgeS002G027082F03AtanReduced q11EdgeS002G027082F03AtanShifted q11EdgeS002G027082F03AtanPositive
    q11EdgeS002G027082F03AtanReduced_exact q11EdgeS002G027082F03AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G027082F03AtanMagnitude = N3.frac (9882127280707105510663) (315404825850000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (315404825850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 315404825849999999999 rfl
  have hInt7 : (1 : Int) * 315404825850000000000 < (9882127280707105510663 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9566722454857105510662 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G027082F03AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G027082F03AtanShifted.lo = N3.frac (602177993571378109815595710729257152831679910269748443332678607131961899852869963321991984692000185520667340478329573761540923171143533146317347653960200003) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_dc435642f8b03cf7
  have hBridge24 : q11EdgeS002G027082F03AtanShifted.hi = N3.frac (602177993588543535144857355770132494980102260504888677920055004660579684991581046378491206889572574004435020302306606655055434037716130600278186582825898173) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_b3a9c94638542e3e
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) - (602177993588543535144857355770132494980102260504888677920055004660579684991581046378491206889572574004435020302306606655055434037716130600278186582825898173 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) = (553977573754136896805201387174560118291655955149230524371648910016639142463013402346811760066342987745256639804362208446312674746527499227920811491962456328023160882132471 : Int) * 100000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G027082F03AtanShifted.hi) = N3.frac (553977573754136896805201387174560118291655955149230524371648910016639142463013402346811760066342987745256639804362208446312674746527499227920811491962456328023160882132471) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) - (602177993571378109815595710729257152831679910269748443332678607131961899852869963321991984692000185520667340478329573761540923171143533146317347653960200003 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) = (553977573754464301312335435029895194373707396215343876670896642708319747232563096279327267653534826396753269455653522736534575551160624556539268549426592813871698278681097 : Int) * 200000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G027082F03AtanShifted.lo) = N3.frac (553977573754464301312335435029895194373707396215343876670896642708319747232563096279327267653534826396753269455653522736534575551160624556539268549426592813871698278681097) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G027082F03AtanPositive.lo = N3.frac (553977573754136896805201387174560118291655955149230524371648910016639142463013402346811760066342987745256639804362208446312674746527499227920811491962456328023160882132471) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_73d071a446324130
  have hBridge46 : q11EdgeS002G027082F03AtanPositive.hi = N3.frac (553977573754464301312335435029895194373707396215343876670896642708319747232563096279327267653534826396753269455653522736534575551160624556539268549426592813871698278681097) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_af47d8125150116d
  have hInt47 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (553977573754136896805201387174560118291655955149230524371648910016639142463013402346811760066342987745256639804362208446312674746527499227920811491962456328023160882132471 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) = (553977573754136896805201387174560118291655955149230524371648910016639142463013402346811760066342987745256639804362208446312674746527499227920811491962456328023160882132471 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G027082F03AtanShifted.hi) = q11EdgeS002G027082F03AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (553977573754464301312335435029895194373707396215343876670896642708319747232563096279327267653534826396753269455653522736534575551160624556539268549426592813871698278681097 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) = (553977573754464301312335435029895194373707396215343876670896642708319747232563096279327267653534826396753269455653522736534575551160624556539268549426592813871698278681097 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G027082F03AtanShifted.lo) = q11EdgeS002G027082F03AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G027082F03AtanValue_exact : atanI q11EdgeS002G027082F03AtanArgument = q11EdgeS002G027082F03AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G027082F03AtanArgument q11EdgeS002G027082F03AtanMagnitude q11EdgeS002G027082F03AtanPositive q11EdgeS002G027082F03AtanValue
    q11EdgeS002G027082F03AtanMagnitude_exact q11EdgeS002G027082F03AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G027082F03AtanArgument = N3.frac (9882127280707105510663) (315404825850000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (315404825850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 315404825849999999999 rfl
  have hInt7 : (0 : Int) * 315404825850000000000 ≤ (9882127280707105510663 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9882127280707105510663 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G027082F03AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G027082F03AtanPositive.lo = N3.frac (553977573754136896805201387174560118291655955149230524371648910016639142463013402346811760066342987745256639804362208446312674746527499227920811491962456328023160882132471) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_73d071a446324130
  have hBridge10 : q11EdgeS002G027082F03AtanPositive.hi = N3.frac (553977573754464301312335435029895194373707396215343876670896642708319747232563096279327267653534826396753269455653522736534575551160624556539268549426592813871698278681097) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_af47d8125150116d
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1692027959513 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) ≤ (553977573754136896805201387174560118291655955149230524371648910016639142463013402346811760066342987745256639804362208446312674746527499227920811491962456328023160882132471 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 346579234003637867128554570848842011819777283339026704233290815687067812883479719337192198370878764840604892038488301495532213227212896054849515304479825742201263275114496 rfl
  have hInt13 : (553977573754136896805201387174560118291655955149230524371648910016639142463013402346811760066342987745256639804362208446312674746527499227920811491962456328023160882132471 : Int) * 1099511627776 < ((1692027959513 : Int)+1) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 13405824425760840231660590024202919360883461202012977022263040943523854252869317100104923965108424512084782489162927504980949177839368422902397598995374257798736724885503 rfl
  have hBridge14 : (rdn q11EdgeS002G027082F03AtanPositive.lo) = N3.frac (1692027959513) 1099511627776 := root129_rdn_cert (1692027959513 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1692027959515 : Int)-1) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) < (553977573754464301312335435029895194373707396215343876670896642708319747232563096279327267653534826396753269455653522736534575551160624556539268549426592813871698278681097 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 346579238154395121819690678860981584607941359072013855084808642312169480009847124456071840524303621957055453123129306441990843381655268067045480698562367210190240871350271 rfl
  have hInt17 : (553977573754464301312335435029895194373707396215343876670896642708319747232563096279327267653534826396753269455653522736534575551160624556539268549426592813871698278681097 : Int) * 1099511627776 ≤ (1692027959515 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 13405820275003585540524482012063346572719385469025826170745214318422187126501911981225281811683567395634221404521922558522319023396996410706432204912832789809759128649728 rfl
  have hBridge18 : (rup q11EdgeS002G027082F03AtanPositive.hi) = N3.frac (1692027959515) 1099511627776 := root129_rup_cert (1692027959515 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G027082F03AtanValue.lo = N3.frac (1692027959513) (1099511627776) := rfl
  have hBridge20 : q11EdgeS002G027082F03AtanValue.hi = N3.frac (1692027959515) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1692027959513 : Int) * 1099511627776 = (1692027959513 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G027082F03AtanPositive.lo) = q11EdgeS002G027082F03AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1692027959515 : Int) * 1099511627776 = (1692027959515 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G027082F03AtanPositive.hi) = q11EdgeS002G027082F03AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G027082F03 : EV := ⟨⟨((5327195345949 : Rat) / 1099511627776), ((1331798836489 : Rat) / 274877906944)⟩, ⟨((3900199287277 : Rat) / 2199023255552), ((3900199287279 : Rat) / 2199023255552)⟩, ⟨((1692027959513 : Rat) / 1099511627776), ((1692027959515 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS002G027082F03AtU_exact : edge q11EdgeS002G027082F03U q11EdgeS002G027082Y = q11EdgeS002G027082F03 := by
  refine q11Edge082_exact q11EdgeS002G027082F03U q11EdgeS002G027082Y q11EdgeS002G027082F03LogArgument q11EdgeS002G027082F03AtanArgument q11EdgeS002G027082F03LogValue q11EdgeS002G027082F03AtanValue q11EdgeS002G027082F03
    q11EdgeS002G027082F03LogArgument_exact q11EdgeS002G027082F03AtanArgument_exact q11EdgeS002G027082F03LogValue_exact q11EdgeS002G027082F03AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G027082F03U = N3.frac (29646381842121316531989) (5034145872028573805000) := rfl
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
  have hInt18 : (0 : Int) * 5034145872028573805000 ≤ (29646381842121316531989 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 29646381842121316531989 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G027082F03U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1006829174405714761 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1006829174405714760 rfl
  have hInt22 : (0 : Int) * 1006829174405714761 ≤ (189242895510000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 189242895510000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G027082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G027082F03LogValue.lo = N3.frac (3900199287277) (1099511627776) := rfl
  have hBridge25 : q11EdgeS002G027082F03LogValue.hi = N3.frac (3900199287279) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (3900199287277 : Int) * (2199023255552 : Int) = (3900199287277 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G027082F03LogValue.lo) = N3.frac (3900199287277) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (3900199287279 : Int) * (2199023255552 : Int) = (3900199287279 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G027082F03LogValue.hi) = N3.frac (3900199287279) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G027082F03AtanValue.lo = N3.frac (1692027959513) (1099511627776) := rfl
  have hBridge37 : q11EdgeS002G027082F03AtanValue.hi = N3.frac (1692027959515) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((3900199287277 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (1701176031725 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G027082F03LogValue.lo) - (1 : Rat)) = N3.frac (1701176031725) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5034145872028573805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (442808153777277453721544320614400 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (29646381842121316531989 : Int) * (1701176031725 : Int) * (442808153777277453721544320614400 : Int) = (2017348568687361468556867441654041 : Int) * 5034145872028573805000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS002G027082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G027082F03LogValue.lo) - (1 : Rat))) = N3.frac (2017348568687361468556867441654041) (442808153777277453721544320614400) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1006829174405714761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (8648596753462450267998912512 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (189242895510000000 : Int) * (1692027959513 : Int) * (8648596753462450267998912512 : Int) = (2501595862047790386614296875 : Int) * 1006829174405714761 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS002G027082Y * q11EdgeS002G027082F03AtanValue.lo) = N3.frac (2501595862047790386614296875) (8648596753462450267998912512) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (442808153777277453721544320614400 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (8648596753462450267998912512 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (442808153777277453721544320614400 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((2017348568687361468556867441654041 : Int) * 8648596753462450267998912512 + (2501595862047790386614296875 : Int) * 442808153777277453721544320614400) * (442808153777277453721544320614400 : Int) = (2145430276824208336351519441654041 : Int) * 442808153777277453721544320614400 * 8648596753462450267998912512 := rfl
  have hBridge57 : ((q11EdgeS002G027082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G027082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS002G027082Y * q11EdgeS002G027082F03AtanValue.lo)) = N3.frac (2145430276824208336351519441654041) (442808153777277453721544320614400) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((3900199287279 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (1701176031727 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G027082F03LogValue.hi) - (1 : Rat)) = N3.frac (1701176031727) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5034145872028573805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (11070203844431936343038608015360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (29646381842121316531989 : Int) * (1701176031727 : Int) * (11070203844431936343038608015360000 : Int) = (50433714217243329477605928674415003 : Int) * 5034145872028573805000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS002G027082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G027082F03LogValue.hi) - (1 : Rat))) = N3.frac (50433714217243329477605928674415003) (11070203844431936343038608015360000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1006829174405714761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (8648596753462450267998912512 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (189242895510000000 : Int) * (1692027959515 : Int) * (8648596753462450267998912512 : Int) = (2501595862050747306856640625 : Int) * 1006829174405714761 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS002G027082Y * q11EdgeS002G027082F03AtanValue.hi) = N3.frac (2501595862050747306856640625) (8648596753462450267998912512) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (11070203844431936343038608015360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (8648596753462450267998912512 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (11070203844431936343038608015360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((50433714217243329477605928674415003 : Int) * 8648596753462450267998912512 + (2501595862050747306856640625 : Int) * 11070203844431936343038608015360000) * (11070203844431936343038608015360000 : Int) = (53635756920668286030382428674415003 : Int) * 11070203844431936343038608015360000 * 8648596753462450267998912512 := rfl
  have hBridge77 : ((q11EdgeS002G027082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G027082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS002G027082Y * q11EdgeS002G027082F03AtanValue.hi)) = N3.frac (53635756920668286030382428674415003) (11070203844431936343038608015360000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (442808153777277453721544320614400 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (5327195345949 : Int) * 442808153777277453721544320614400 ≤ (2145430276824208336351519441654041 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 318039530907919653980497527177216 rfl
  have hInt80 : (2145430276824208336351519441654041 : Int) * 1099511627776 < ((5327195345949 : Int)+1) * 442808153777277453721544320614400 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 124768622869357799741046793437183 rfl
  have hBridge81 : (rdn ((q11EdgeS002G027082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G027082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS002G027082Y * q11EdgeS002G027082F03AtanValue.lo))) = N3.frac (5327195345949) 1099511627776 := root129_rdn_cert (5327195345949 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (11070203844431936343038608015360000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((5327195345956 : Int)-1) * 11070203844431936343038608015360000 < (53635756920668286030382428674415003 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10884343601650561286906719217123327 rfl
  have hInt84 : (53635756920668286030382428674415003 : Int) * 1099511627776 ≤ (5327195345956 : Int) * 11070203844431936343038608015360000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 185860242781375056131888798236672 rfl
  have hBridge85 : (rup ((q11EdgeS002G027082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G027082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS002G027082Y * q11EdgeS002G027082F03AtanValue.hi))) = N3.frac (5327195345956) 1099511627776 := root129_rup_cert (5327195345956 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G027082F03.g.lo = N3.frac (5327195345949) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (5327195345949 : Int) * 1099511627776 = (5327195345949 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G027082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G027082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS002G027082Y * q11EdgeS002G027082F03AtanValue.lo))) = q11EdgeS002G027082F03.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G027082F03.g.hi = N3.frac (1331798836489) (274877906944) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (5327195345956 : Int) * 274877906944 = (1331798836489 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G027082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G027082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS002G027082Y * q11EdgeS002G027082F03AtanValue.hi))) = q11EdgeS002G027082F03.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G027082F03.l.lo = N3.frac (3900199287277) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (3900199287277 : Int) * 2199023255552 = (3900199287277 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G027082F03LogValue.lo) = q11EdgeS002G027082F03.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G027082F03.l.hi = N3.frac (3900199287279) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (3900199287279 : Int) * 2199023255552 = (3900199287279 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G027082F03LogValue.hi) = q11EdgeS002G027082F03.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G027082F03.a.lo = N3.frac (1692027959513) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1692027959513 : Int) * 1099511627776 = (1692027959513 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS002G027082F03AtanValue.lo = q11EdgeS002G027082F03.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G027082F03.a.hi = N3.frac (1692027959515) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1692027959515 : Int) * 1099511627776 = (1692027959515 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS002G027082F03AtanValue.hi = q11EdgeS002G027082F03.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G027082F03_exact : edge (q11EdgeS002G027082X + frequencyEdge 3) q11EdgeS002G027082Y = q11EdgeS002G027082F03 := by
  rw [q11EdgeS002G027082F03U_exact]
  exact q11EdgeS002G027082F03AtU_exact

end Li2Lean.P0.Q11Data
end
