/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S002G036.Coordinates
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
def q11EdgeS002G036082F03U : Rat := ((29666442495657011828349 : Rat) / 5040134484344442005000)
def q11EdgeS002G036082F03LogArgument : Rat := ((881150156594877673866035003124100495840065801 : Rat) / 25402955620278014310395841134808420025000000)
def q11EdgeS002G036082F03AtanArgument : Rat := ((9888814165219003942783 : Rat) / 341946429650000000000)
theorem q11EdgeS002G036082F03U_exact : q11EdgeS002G036082X + frequencyEdge 3 = q11EdgeS002G036082F03U := by
  have hBridge1 : q11EdgeS002G036082X = N3.frac (12025971800451464810849) (5040134484344442005000) := rfl
  have hBridge2 : frequencyEdge 3 = N3.frac (7) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5040134484344442005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5040134484344442005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12025971800451464810849 : Int) * 2 + (7 : Int) * 5040134484344442005000) * (5040134484344442005000 : Int) = (29666442495657011828349 : Int) * 5040134484344442005000 * 2 := rfl
  have hBridge7 : (q11EdgeS002G036082X + frequencyEdge 3) = N3.frac (29666442495657011828349) (5040134484344442005000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS002G036082F03U = N3.frac (29666442495657011828349) (5040134484344442005000) := rfl
  have hInt9 : (5040134484344442005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5040134484344442005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (29666442495657011828349 : Int) * 5040134484344442005000 = (29666442495657011828349 : Int) * 5040134484344442005000 := rfl
  have hBridge12 : (q11EdgeS002G036082X + frequencyEdge 3) = q11EdgeS002G036082F03U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS002G036082F03LogArgument_exact : q11EdgeS002G036082F03U ^ 2 + q11EdgeS002G036082Y ^ 2 = q11EdgeS002G036082F03LogArgument := by
  have hBridge1 : q11EdgeS002G036082F03U = N3.frac (29666442495657011828349) (5040134484344442005000) := rfl
  have hInt2 : (5040134484344442005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5040134484344442005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25402955620278014310395841134808420025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (29666442495657011828349 : Int) * (29666442495657011828349 : Int) * (25402955620278014310395841134808420025000000 : Int) = (880097810348124232273932503124100495840065801 : Int) * 5040134484344442005000 * 5040134484344442005000 := rfl
  have hBridge6 : (q11EdgeS002G036082F03U * q11EdgeS002G036082F03U) = N3.frac (880097810348124232273932503124100495840065801) (25402955620278014310395841134808420025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G036082F03U ^ 2) = (q11EdgeS002G036082F03U * q11EdgeS002G036082F03U) := pow_two q11EdgeS002G036082F03U
  have hBridge8 : (q11EdgeS002G036082F03U ^ 2) = N3.frac (880097810348124232273932503124100495840065801) (25402955620278014310395841134808420025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G036082Y = N3.frac (205167857790000000) (1008026896868888401) := rfl
  have hInt10 : (1008026896868888401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1008026896868888401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1016118224811120572415833645392336801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (205167857790000000 : Int) * (205167857790000000 : Int) * (1016118224811120572415833645392336801 : Int) = (42093849870137663684100000000000000 : Int) * 1008026896868888401 * 1008026896868888401 := rfl
  have hBridge14 : (q11EdgeS002G036082Y * q11EdgeS002G036082Y) = N3.frac (42093849870137663684100000000000000) (1016118224811120572415833645392336801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS002G036082Y ^ 2) = (q11EdgeS002G036082Y * q11EdgeS002G036082Y) := pow_two q11EdgeS002G036082Y
  have hBridge16 : (q11EdgeS002G036082Y ^ 2) = N3.frac (42093849870137663684100000000000000) (1016118224811120572415833645392336801) := hBridge15.trans hBridge14
  have hInt17 : (25402955620278014310395841134808420025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1016118224811120572415833645392336801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (25402955620278014310395841134808420025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((880097810348124232273932503124100495840065801 : Int) * 1016118224811120572415833645392336801 + (42093849870137663684100000000000000 : Int) * 25402955620278014310395841134808420025000000) * (25402955620278014310395841134808420025000000 : Int) = (881150156594877673866035003124100495840065801 : Int) * 25402955620278014310395841134808420025000000 * 1016118224811120572415833645392336801 := rfl
  have hBridge21 : ((q11EdgeS002G036082F03U ^ 2) + (q11EdgeS002G036082Y ^ 2)) = N3.frac (881150156594877673866035003124100495840065801) (25402955620278014310395841134808420025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G036082F03LogArgument = N3.frac (881150156594877673866035003124100495840065801) (25402955620278014310395841134808420025000000) := rfl
  have hInt23 : (25402955620278014310395841134808420025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25402955620278014310395841134808420025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (881150156594877673866035003124100495840065801 : Int) * 25402955620278014310395841134808420025000000 = (881150156594877673866035003124100495840065801 : Int) * 25402955620278014310395841134808420025000000 := rfl
  have hBridge26 : ((q11EdgeS002G036082F03U ^ 2) + (q11EdgeS002G036082Y ^ 2)) = q11EdgeS002G036082F03LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G036082F03AtanArgument_exact : q11EdgeS002G036082F03U / q11EdgeS002G036082Y = q11EdgeS002G036082F03AtanArgument := by
  have hBridge1 : q11EdgeS002G036082F03U = N3.frac (29666442495657011828349) (5040134484344442005000) := rfl
  have hBridge2 : q11EdgeS002G036082Y = N3.frac (205167857790000000) (1008026896868888401) := rfl
  have hInt3 : (5040134484344442005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1008026896868888401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (341946429650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (205167857790000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (29666442495657011828349 : Int) * 1008026896868888401 * (341946429650000000000 : Int) = (9888814165219003942783 : Int) * 5040134484344442005000 * (205167857790000000 : Int) := rfl
  have hBridge8 : (q11EdgeS002G036082F03U / q11EdgeS002G036082Y) = N3.frac (9888814165219003942783) (341946429650000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G036082F03AtanArgument = N3.frac (9888814165219003942783) (341946429650000000000) := rfl
  have hInt10 : (341946429650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (341946429650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (9888814165219003942783 : Int) * 341946429650000000000 = (9888814165219003942783 : Int) * 341946429650000000000 := rfl
  have hBridge13 : (q11EdgeS002G036082F03U / q11EdgeS002G036082Y) = q11EdgeS002G036082F03AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G036082F03LogK : Int := 5
def q11EdgeS002G036082F03LogDown : Rat := ((1191833316409 : Rat) / 1099511627776)
def q11EdgeS002G036082F03LogUp : Rat := ((595916658205 : Rat) / 549755813888)
def q11EdgeS002G036082F03LogY : Rat := ((92321688633 : Rat) / 2291344944185)
theorem q11EdgeS002G036082F03LogK_exact : logRed q11EdgeS002G036082F03LogArgument = q11EdgeS002G036082F03LogK := by
  have hBridge1 : q11EdgeS002G036082F03LogArgument = N3.frac (881150156594877673866035003124100495840065801) (25402955620278014310395841134808420025000000) := rfl
  have hInt2 : (25402955620278014310395841134808420025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-7048223284852999243188657267407078747425799 : Int) * 881150156594877673866035003124100495840065801 + (244481120386097582085072357535899170170720621 : Int) * 25402955620278014310395841134808420025000000 = 1 := rfl
  have hBridge4 : q11EdgeS002G036082F03LogArgument.num = (881150156594877673866035003124100495840065801 : Int) ∧ q11EdgeS002G036082F03LogArgument.den = (25402955620278014310395841134808420025000000 : Nat) := N3.canonical hInt2 (-7048223284852999243188657267407078747425799) (244481120386097582085072357535899170170720621) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 149 ≤ 881150156594877673866035003124100495840065801 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (881150156594877673866035003124100495840065801 : Nat) < 2 ^ (149 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 881150156594877673866035003124100495840065801 = 149 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 25402955620278014310395841134808420025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (25402955620278014310395841134808420025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 25402955620278014310395841134808420025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt12 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt13 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge14 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (5 : Int) = (32 : Rat) := hBridge14
  have hBridge16 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge15.trans hBridge11
  have hInt17 : (25402955620278014310395841134808420025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (812894579848896457932666916313869440800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (881150156594877673866035003124100495840065801 : Int) * 1 * (812894579848896457932666916313869440800000000 : Int) = (881150156594877673866035003124100495840065801 : Int) * 25402955620278014310395841134808420025000000 * (32 : Int) := rfl
  have hBridge22 : (q11EdgeS002G036082F03LogArgument / pow2z (5 : Int)) = N3.frac (881150156594877673866035003124100495840065801) (812894579848896457932666916313869440800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (812894579848896457932666916313869440800000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 812894579848896457932666916313869440799999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (881150156594877673866035003124100495840065801 : Int) * 3 ≤ (4 : Int) * 812894579848896457932666916313869440800000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 608127849610952810132562655883176275679802597 rfl
  have hBridge42 : (q11EdgeS002G036082F03LogArgument / pow2z (5 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (812894579848896457932666916313869440800000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 812894579848896457932666916313869440799999999 rfl
  have hInt45 : (2 : Int) * 812894579848896457932666916313869440800000000 ≤ (881150156594877673866035003124100495840065801 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1017661310086840105732771176744562605920197403 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS002G036082F03LogArgument / pow2z (5 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (149 : Int) - 144 = 5 := rfl
  have he : (Nat.log2 q11EdgeS002G036082F03LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G036082F03LogArgument.den : Int) = 5 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 881150156594877673866035003124100495840065801 : Int) - (Nat.log2 25402955620278014310395841134808420025000000 : Int)) = 5
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS002G036082F03LogArgument (5) he hBridge42 hBridge46
theorem q11EdgeS002G036082F03LogDown_exact : rdn (q11EdgeS002G036082F03LogArgument / pow2z q11EdgeS002G036082F03LogK) = q11EdgeS002G036082F03LogDown := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G036082F03LogK = pow2z (5 : Int) := by simp only [q11EdgeS002G036082F03LogK]
  have hBridge8 : pow2z q11EdgeS002G036082F03LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G036082F03LogArgument = N3.frac (881150156594877673866035003124100495840065801) (25402955620278014310395841134808420025000000) := rfl
  have hInt10 : (25402955620278014310395841134808420025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (812894579848896457932666916313869440800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (881150156594877673866035003124100495840065801 : Int) * 1 * (812894579848896457932666916313869440800000000 : Int) = (881150156594877673866035003124100495840065801 : Int) * 25402955620278014310395841134808420025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS002G036082F03LogArgument / pow2z q11EdgeS002G036082F03LogK) = N3.frac (881150156594877673866035003124100495840065801) (812894579848896457932666916313869440800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (812894579848896457932666916313869440800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1191833316409 : Int) * 812894579848896457932666916313869440800000000 ≤ (881150156594877673866035003124100495840065801 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 500325019301034355658700324817171329259288576 rfl
  have hInt18 : (881150156594877673866035003124100495840065801 : Int) * 1099511627776 < ((1191833316409 : Int)+1) * 812894579848896457932666916313869440800000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 312569560547862102273966591496698111540711423 rfl
  have hBridge19 : (rdn (q11EdgeS002G036082F03LogArgument / pow2z q11EdgeS002G036082F03LogK)) = N3.frac (1191833316409) 1099511627776 := root129_rdn_cert (1191833316409 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G036082F03LogDown = N3.frac (1191833316409) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1191833316409 : Int) * 1099511627776 = (1191833316409 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS002G036082F03LogArgument / pow2z q11EdgeS002G036082F03LogK)) = q11EdgeS002G036082F03LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G036082F03LogUp_exact : rup (q11EdgeS002G036082F03LogArgument / pow2z q11EdgeS002G036082F03LogK) = q11EdgeS002G036082F03LogUp := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G036082F03LogK = pow2z (5 : Int) := by simp only [q11EdgeS002G036082F03LogK]
  have hBridge8 : pow2z q11EdgeS002G036082F03LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G036082F03LogArgument = N3.frac (881150156594877673866035003124100495840065801) (25402955620278014310395841134808420025000000) := rfl
  have hInt10 : (25402955620278014310395841134808420025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (812894579848896457932666916313869440800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (881150156594877673866035003124100495840065801 : Int) * 1 * (812894579848896457932666916313869440800000000 : Int) = (881150156594877673866035003124100495840065801 : Int) * 25402955620278014310395841134808420025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS002G036082F03LogArgument / pow2z q11EdgeS002G036082F03LogK) = N3.frac (881150156594877673866035003124100495840065801) (812894579848896457932666916313869440800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (812894579848896457932666916313869440800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1191833316410 : Int)-1) * 812894579848896457932666916313869440800000000 < (881150156594877673866035003124100495840065801 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 500325019301034355658700324817171329259288575 rfl
  have hInt18 : (881150156594877673866035003124100495840065801 : Int) * 1099511627776 ≤ (1191833316410 : Int) * 812894579848896457932666916313869440800000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 312569560547862102273966591496698111540711424 rfl
  have hBridge19 : (rup (q11EdgeS002G036082F03LogArgument / pow2z q11EdgeS002G036082F03LogK)) = N3.frac (1191833316410) 1099511627776 := root129_rup_cert (1191833316410 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G036082F03LogUp = N3.frac (595916658205) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1191833316410 : Int) * 549755813888 = (595916658205 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS002G036082F03LogArgument / pow2z q11EdgeS002G036082F03LogK)) = q11EdgeS002G036082F03LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G036082F03LogY_exact : logCoordinate q11EdgeS002G036082F03LogDown = q11EdgeS002G036082F03LogY := by
  have hBridge1 : q11EdgeS002G036082F03LogDown = N3.frac (1191833316409) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1191833316409 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (92321688633 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS002G036082F03LogDown - (1 : Rat)) = N3.frac (92321688633) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1191833316409 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2291344944185 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS002G036082F03LogDown + (1 : Rat)) = N3.frac (2291344944185) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2291344944185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2291344944185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (92321688633 : Int) * 1099511627776 * (2291344944185 : Int) = (92321688633 : Int) * 1099511627776 * (2291344944185 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G036082F03LogDown - (1 : Rat)) / (q11EdgeS002G036082F03LogDown + (1 : Rat))) = N3.frac (92321688633) (2291344944185) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G036082F03LogDown = ((q11EdgeS002G036082F03LogDown - (1 : Rat)) / (q11EdgeS002G036082F03LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G036082F03LogDown = N3.frac (92321688633) (2291344944185) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G036082F03LogY = N3.frac (92321688633) (2291344944185) := rfl
  have hInt23 : (2291344944185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2291344944185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (92321688633 : Int) * 2291344944185 = (92321688633 : Int) * 2291344944185 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G036082F03LogDown = q11EdgeS002G036082F03LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G036082F03LogH0 : Rat := ((307348176040218203105141572091496203294660813454762896499377974425574014631677469256458432084718254524288031840660944498063068 : Rat) / 307181787257124191881686080874655186907658921324671240698349190607853230816198597173698519535366048509822423928356702861328125)
def q11EdgeS002G036082F03LogH1 : Rat := ((58564955994092868336997494402476736426728825102377390982607773315926882974673768849235991757062233261 : Rat) / 175523701985842270486434502272439863119844516219172795458680854605233793507764176099639002794902734375)
def q11EdgeS002G036082F03LogH2 : Rat := ((2231349008957588159555048780998537346668224519988211784100291093093042179808 : Rat) / 11143806637868688094417557460516108220599149064638787762291972122984885828125)
def q11EdgeS002G036082F03LogH3 : Rat := ((303601087272640891499140514353328743385510875212247 : Rat) / 2122524051917893252016038255380577429155450025998125)
def q11EdgeS002G036082F03LogH4 : Rat := ((57829587833392205831134676 : Rat) / 519775903670973915766108275)
def q11EdgeS002G036082F03LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G036082F03LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G036082F03LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G036082F03LogP1 : Rat := ((8523294192048601408689 : Rat) / 5250261653242160765314225)
def q11EdgeS002G036082F03LogP2 : Rat := ((72646543884209421072806306165502555204698721 : Rat) / 27565247427505107169039457862085421157862987350625)
def q11EdgeS002G036082F03LogP3 : Rat := ((619187865560686003510692234048625267647454029967705778592436586769 : Rat) / 144724761530762183044383863123585821046742195644659581328467170428375140625)
def q11EdgeS002G036082F03LogP4 : Rat := ((5277520338320365239767759216953977631372286114942286533122553217153599703365876379035841 : Rat) / 759842865739576928512703473040865208311015221728020759561388980975038067133178251513588756687890625)
def q11EdgeS002G036082F03LogP5 : Rat := ((44981858448024339006258447181548007817922250117816323888343823557420621267821330856896968281929644380219822449 : Rat) / 3989373860482132362099819232138379050748817160060665463614924553348743257353228534723357396563195435192499012056580556640625)
def q11EdgeS002G036082F03LogP6 : Rat := ((383393612857598164212704852678089155523896242844387795497114237383568951525116331259213982725387092628388185182900411906502865859361 : Rat) / 20945256600135981459581908915675383992822213825582864580825870408133191860384580698368680849819914511379422991606843131480396712396823605488525390625)
theorem q11EdgeS002G036082F03LogH6_exact : hsum (q11EdgeS002G036082F03LogY ^ 2) 6 0 = q11EdgeS002G036082F03LogH6 := by
  have hBridge1 : q11EdgeS002G036082F03LogY = N3.frac (92321688633) (2291344944185) := rfl
  have hInt2 : (2291344944185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2291344944185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5250261653242160765314225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (92321688633 : Int) * (92321688633 : Int) * (5250261653242160765314225 : Int) = (8523294192048601408689 : Int) * 2291344944185 * 2291344944185 := rfl
  have hBridge6 : (q11EdgeS002G036082F03LogY * q11EdgeS002G036082F03LogY) = N3.frac (8523294192048601408689) (5250261653242160765314225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G036082F03LogY ^ 2) = (q11EdgeS002G036082F03LogY * q11EdgeS002G036082F03LogY) := pow_two q11EdgeS002G036082F03LogY
  have hBridge8 : (q11EdgeS002G036082F03LogY ^ 2) = N3.frac (8523294192048601408689) (5250261653242160765314225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G036082F03LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G036082F03LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G036082F03LogH5_exact : hsum (q11EdgeS002G036082F03LogY ^ 2) 5 1 = q11EdgeS002G036082F03LogH5 := by
  have hBridge1 : q11EdgeS002G036082F03LogY = N3.frac (92321688633) (2291344944185) := rfl
  have hInt2 : (2291344944185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2291344944185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5250261653242160765314225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (92321688633 : Int) * (92321688633 : Int) * (5250261653242160765314225 : Int) = (8523294192048601408689 : Int) * 2291344944185 * 2291344944185 := rfl
  have hBridge6 : (q11EdgeS002G036082F03LogY * q11EdgeS002G036082F03LogY) = N3.frac (8523294192048601408689) (5250261653242160765314225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G036082F03LogY ^ 2) = (q11EdgeS002G036082F03LogY * q11EdgeS002G036082F03LogY) := pow_two q11EdgeS002G036082F03LogY
  have hBridge8 : (q11EdgeS002G036082F03LogY ^ 2) = N3.frac (8523294192048601408689) (5250261653242160765314225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G036082F03LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G036082F03LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (5250261653242160765314225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (8523294192048601408689 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 5250261653242160765314225 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G036082F03LogY ^ 2) * q11EdgeS002G036082F03LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G036082F03LogY ^ 2) * q11EdgeS002G036082F03LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G036082F03LogY ^ 2) * q11EdgeS002G036082F03LogH6)) = q11EdgeS002G036082F03LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G036082F03LogY ^ 2) 5 0 q11EdgeS002G036082F03LogH6 q11EdgeS002G036082F03LogH5 q11EdgeS002G036082F03LogH6_exact hBridge32
theorem q11EdgeS002G036082F03LogH4_exact : hsum (q11EdgeS002G036082F03LogY ^ 2) 4 2 = q11EdgeS002G036082F03LogH4 := by
  have hBridge1 : q11EdgeS002G036082F03LogY = N3.frac (92321688633) (2291344944185) := rfl
  have hInt2 : (2291344944185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2291344944185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5250261653242160765314225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (92321688633 : Int) * (92321688633 : Int) * (5250261653242160765314225 : Int) = (8523294192048601408689 : Int) * 2291344944185 * 2291344944185 := rfl
  have hBridge6 : (q11EdgeS002G036082F03LogY * q11EdgeS002G036082F03LogY) = N3.frac (8523294192048601408689) (5250261653242160765314225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G036082F03LogY ^ 2) = (q11EdgeS002G036082F03LogY * q11EdgeS002G036082F03LogY) := pow_two q11EdgeS002G036082F03LogY
  have hBridge8 : (q11EdgeS002G036082F03LogY ^ 2) = N3.frac (8523294192048601408689) (5250261653242160765314225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G036082F03LogH4 = N3.frac (57829587833392205831134676) (519775903670973915766108275) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G036082F03LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (5250261653242160765314225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (57752878185663768418456475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (8523294192048601408689 : Int) * (1 : Int) * (57752878185663768418456475 : Int) = (8523294192048601408689 : Int) * 5250261653242160765314225 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G036082F03LogY ^ 2) * q11EdgeS002G036082F03LogH5) = N3.frac (8523294192048601408689) (57752878185663768418456475) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (57752878185663768418456475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (519775903670973915766108275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 57752878185663768418456475 + (8523294192048601408689 : Int) * 9) * (519775903670973915766108275 : Int) = (57829587833392205831134676 : Int) * 9 * 57752878185663768418456475 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G036082F03LogY ^ 2) * q11EdgeS002G036082F03LogH5)) = N3.frac (57829587833392205831134676) (519775903670973915766108275) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (519775903670973915766108275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (519775903670973915766108275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (57829587833392205831134676 : Int) * 519775903670973915766108275 = (57829587833392205831134676 : Int) * 519775903670973915766108275 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G036082F03LogY ^ 2) * q11EdgeS002G036082F03LogH5)) = q11EdgeS002G036082F03LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G036082F03LogY ^ 2) 4 1 q11EdgeS002G036082F03LogH5 q11EdgeS002G036082F03LogH4 q11EdgeS002G036082F03LogH5_exact hBridge32
theorem q11EdgeS002G036082F03LogH3_exact : hsum (q11EdgeS002G036082F03LogY ^ 2) 3 3 = q11EdgeS002G036082F03LogH3 := by
  have hBridge1 : q11EdgeS002G036082F03LogY = N3.frac (92321688633) (2291344944185) := rfl
  have hInt2 : (2291344944185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2291344944185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5250261653242160765314225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (92321688633 : Int) * (92321688633 : Int) * (5250261653242160765314225 : Int) = (8523294192048601408689 : Int) * 2291344944185 * 2291344944185 := rfl
  have hBridge6 : (q11EdgeS002G036082F03LogY * q11EdgeS002G036082F03LogY) = N3.frac (8523294192048601408689) (5250261653242160765314225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G036082F03LogY ^ 2) = (q11EdgeS002G036082F03LogY * q11EdgeS002G036082F03LogY) := pow_two q11EdgeS002G036082F03LogY
  have hBridge8 : (q11EdgeS002G036082F03LogY ^ 2) = N3.frac (8523294192048601408689) (5250261653242160765314225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G036082F03LogH3 = N3.frac (303601087272640891499140514353328743385510875212247) (2122524051917893252016038255380577429155450025998125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G036082F03LogH4 = N3.frac (57829587833392205831134676) (519775903670973915766108275) := rfl
  have hInt19 : (5250261653242160765314225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (519775903670973915766108275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (303217721702556178859434036482939632736492860856875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (8523294192048601408689 : Int) * (57829587833392205831134676 : Int) * (303217721702556178859434036482939632736492860856875 : Int) = (54766510012101805672353981484158664145430622196 : Int) * 5250261653242160765314225 * 519775903670973915766108275 := rfl
  have hBridge23 : ((q11EdgeS002G036082F03LogY ^ 2) * q11EdgeS002G036082F03LogH4) = N3.frac (54766510012101805672353981484158664145430622196) (303217721702556178859434036482939632736492860856875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (303217721702556178859434036482939632736492860856875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2122524051917893252016038255380577429155450025998125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 303217721702556178859434036482939632736492860856875 + (54766510012101805672353981484158664145430622196 : Int) * 7) * (2122524051917893252016038255380577429155450025998125 : Int) = (303601087272640891499140514353328743385510875212247 : Int) * 7 * 303217721702556178859434036482939632736492860856875 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G036082F03LogY ^ 2) * q11EdgeS002G036082F03LogH4)) = N3.frac (303601087272640891499140514353328743385510875212247) (2122524051917893252016038255380577429155450025998125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2122524051917893252016038255380577429155450025998125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2122524051917893252016038255380577429155450025998125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (303601087272640891499140514353328743385510875212247 : Int) * 2122524051917893252016038255380577429155450025998125 = (303601087272640891499140514353328743385510875212247 : Int) * 2122524051917893252016038255380577429155450025998125 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G036082F03LogY ^ 2) * q11EdgeS002G036082F03LogH4)) = q11EdgeS002G036082F03LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G036082F03LogY ^ 2) 3 2 q11EdgeS002G036082F03LogH4 q11EdgeS002G036082F03LogH3 q11EdgeS002G036082F03LogH4_exact hBridge32
theorem q11EdgeS002G036082F03LogH2_exact : hsum (q11EdgeS002G036082F03LogY ^ 2) 2 4 = q11EdgeS002G036082F03LogH2 := by
  have hBridge1 : q11EdgeS002G036082F03LogY = N3.frac (92321688633) (2291344944185) := rfl
  have hInt2 : (2291344944185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2291344944185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5250261653242160765314225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (92321688633 : Int) * (92321688633 : Int) * (5250261653242160765314225 : Int) = (8523294192048601408689 : Int) * 2291344944185 * 2291344944185 := rfl
  have hBridge6 : (q11EdgeS002G036082F03LogY * q11EdgeS002G036082F03LogY) = N3.frac (8523294192048601408689) (5250261653242160765314225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G036082F03LogY ^ 2) = (q11EdgeS002G036082F03LogY * q11EdgeS002G036082F03LogY) := pow_two q11EdgeS002G036082F03LogY
  have hBridge8 : (q11EdgeS002G036082F03LogY ^ 2) = N3.frac (8523294192048601408689) (5250261653242160765314225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G036082F03LogH2 = N3.frac (2231349008957588159555048780998537346668224519988211784100291093093042179808) (11143806637868688094417557460516108220599149064638787762291972122984885828125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G036082F03LogH3 = N3.frac (303601087272640891499140514353328743385510875212247) (2122524051917893252016038255380577429155450025998125) := rfl
  have hInt19 : (5250261653242160765314225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2122524051917893252016038255380577429155450025998125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (11143806637868688094417557460516108220599149064638787762291972122984885828125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (8523294192048601408689 : Int) * (303601087272640891499140514353328743385510875212247 : Int) * (11143806637868688094417557460516108220599149064638787762291972122984885828125 : Int) = (2587681383850540671537288895315702548394707060454231641896668496065014183 : Int) * 5250261653242160765314225 * 2122524051917893252016038255380577429155450025998125 := rfl
  have hBridge23 : ((q11EdgeS002G036082F03LogY ^ 2) * q11EdgeS002G036082F03LogH3) = N3.frac (2587681383850540671537288895315702548394707060454231641896668496065014183) (11143806637868688094417557460516108220599149064638787762291972122984885828125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (11143806637868688094417557460516108220599149064638787762291972122984885828125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11143806637868688094417557460516108220599149064638787762291972122984885828125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 11143806637868688094417557460516108220599149064638787762291972122984885828125 + (2587681383850540671537288895315702548394707060454231641896668496065014183 : Int) * 5) * (11143806637868688094417557460516108220599149064638787762291972122984885828125 : Int) = (2231349008957588159555048780998537346668224519988211784100291093093042179808 : Int) * 5 * 11143806637868688094417557460516108220599149064638787762291972122984885828125 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G036082F03LogY ^ 2) * q11EdgeS002G036082F03LogH3)) = N3.frac (2231349008957588159555048780998537346668224519988211784100291093093042179808) (11143806637868688094417557460516108220599149064638787762291972122984885828125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11143806637868688094417557460516108220599149064638787762291972122984885828125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11143806637868688094417557460516108220599149064638787762291972122984885828125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2231349008957588159555048780998537346668224519988211784100291093093042179808 : Int) * 11143806637868688094417557460516108220599149064638787762291972122984885828125 = (2231349008957588159555048780998537346668224519988211784100291093093042179808 : Int) * 11143806637868688094417557460516108220599149064638787762291972122984885828125 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G036082F03LogY ^ 2) * q11EdgeS002G036082F03LogH3)) = q11EdgeS002G036082F03LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G036082F03LogY ^ 2) 2 3 q11EdgeS002G036082F03LogH3 q11EdgeS002G036082F03LogH2 q11EdgeS002G036082F03LogH3_exact hBridge32
theorem q11EdgeS002G036082F03LogH1_exact : hsum (q11EdgeS002G036082F03LogY ^ 2) 1 5 = q11EdgeS002G036082F03LogH1 := by
  have hBridge1 : q11EdgeS002G036082F03LogY = N3.frac (92321688633) (2291344944185) := rfl
  have hInt2 : (2291344944185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2291344944185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5250261653242160765314225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (92321688633 : Int) * (92321688633 : Int) * (5250261653242160765314225 : Int) = (8523294192048601408689 : Int) * 2291344944185 * 2291344944185 := rfl
  have hBridge6 : (q11EdgeS002G036082F03LogY * q11EdgeS002G036082F03LogY) = N3.frac (8523294192048601408689) (5250261653242160765314225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G036082F03LogY ^ 2) = (q11EdgeS002G036082F03LogY * q11EdgeS002G036082F03LogY) := pow_two q11EdgeS002G036082F03LogY
  have hBridge8 : (q11EdgeS002G036082F03LogY ^ 2) = N3.frac (8523294192048601408689) (5250261653242160765314225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G036082F03LogH1 = N3.frac (58564955994092868336997494402476736426728825102377390982607773315926882974673768849235991757062233261) (175523701985842270486434502272439863119844516219172795458680854605233793507764176099639002794902734375) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G036082F03LogH2 = N3.frac (2231349008957588159555048780998537346668224519988211784100291093093042179808) (11143806637868688094417557460516108220599149064638787762291972122984885828125) := rfl
  have hInt19 : (5250261653242160765314225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11143806637868688094417557460516108220599149064638787762291972122984885828125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (58507900661947423495478167424146621039948172073057598486226951535077931169254725366546334264967578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (8523294192048601408689 : Int) * (2231349008957588159555048780998537346668224519988211784100291093093042179808 : Int) * (58507900661947423495478167424146621039948172073057598486226951535077931169254725366546334264967578125 : Int) = (19018444048481613839775659443371795593551009773264165460273926949650601806347827563219164031551712 : Int) * 5250261653242160765314225 * 11143806637868688094417557460516108220599149064638787762291972122984885828125 := rfl
  have hBridge23 : ((q11EdgeS002G036082F03LogY ^ 2) * q11EdgeS002G036082F03LogH2) = N3.frac (19018444048481613839775659443371795593551009773264165460273926949650601806347827563219164031551712) (58507900661947423495478167424146621039948172073057598486226951535077931169254725366546334264967578125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (58507900661947423495478167424146621039948172073057598486226951535077931169254725366546334264967578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (175523701985842270486434502272439863119844516219172795458680854605233793507764176099639002794902734375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 58507900661947423495478167424146621039948172073057598486226951535077931169254725366546334264967578125 + (19018444048481613839775659443371795593551009773264165460273926949650601806347827563219164031551712 : Int) * 3) * (175523701985842270486434502272439863119844516219172795458680854605233793507764176099639002794902734375 : Int) = (58564955994092868336997494402476736426728825102377390982607773315926882974673768849235991757062233261 : Int) * 3 * 58507900661947423495478167424146621039948172073057598486226951535077931169254725366546334264967578125 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G036082F03LogY ^ 2) * q11EdgeS002G036082F03LogH2)) = N3.frac (58564955994092868336997494402476736426728825102377390982607773315926882974673768849235991757062233261) (175523701985842270486434502272439863119844516219172795458680854605233793507764176099639002794902734375) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (175523701985842270486434502272439863119844516219172795458680854605233793507764176099639002794902734375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (175523701985842270486434502272439863119844516219172795458680854605233793507764176099639002794902734375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (58564955994092868336997494402476736426728825102377390982607773315926882974673768849235991757062233261 : Int) * 175523701985842270486434502272439863119844516219172795458680854605233793507764176099639002794902734375 = (58564955994092868336997494402476736426728825102377390982607773315926882974673768849235991757062233261 : Int) * 175523701985842270486434502272439863119844516219172795458680854605233793507764176099639002794902734375 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G036082F03LogY ^ 2) * q11EdgeS002G036082F03LogH2)) = q11EdgeS002G036082F03LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G036082F03LogY ^ 2) 1 4 q11EdgeS002G036082F03LogH2 q11EdgeS002G036082F03LogH1 q11EdgeS002G036082F03LogH2_exact hBridge32
theorem q11EdgeS002G036082F03LogH0_exact : hsum (q11EdgeS002G036082F03LogY ^ 2) 0 6 = q11EdgeS002G036082F03LogH0 := by
  have hBridge1 : q11EdgeS002G036082F03LogY = N3.frac (92321688633) (2291344944185) := rfl
  have hInt2 : (2291344944185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2291344944185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5250261653242160765314225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (92321688633 : Int) * (92321688633 : Int) * (5250261653242160765314225 : Int) = (8523294192048601408689 : Int) * 2291344944185 * 2291344944185 := rfl
  have hBridge6 : (q11EdgeS002G036082F03LogY * q11EdgeS002G036082F03LogY) = N3.frac (8523294192048601408689) (5250261653242160765314225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G036082F03LogY ^ 2) = (q11EdgeS002G036082F03LogY * q11EdgeS002G036082F03LogY) := pow_two q11EdgeS002G036082F03LogY
  have hBridge8 : (q11EdgeS002G036082F03LogY ^ 2) = N3.frac (8523294192048601408689) (5250261653242160765314225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G036082F03LogH0 = N3.frac (307348176040218203105141572091496203294660813454762896499377974425574014631677469256458432084718254524288031840660944498063068) (307181787257124191881686080874655186907658921324671240698349190607853230816198597173698519535366048509822423928356702861328125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G036082F03LogH1 = N3.frac (58564955994092868336997494402476736426728825102377390982607773315926882974673768849235991757062233261) (175523701985842270486434502272439863119844516219172795458680854605233793507764176099639002794902734375) := rfl
  have hInt19 : (5250261653242160765314225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (175523701985842270486434502272439863119844516219172795458680854605233793507764176099639002794902734375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (307181787257124191881686080874655186907658921324671240698349190607853230816198597173698519535366048509822423928356702861328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (8523294192048601408689 : Int) * (58564955994092868336997494402476736426728825102377390982607773315926882974673768849235991757062233261 : Int) * (307181787257124191881686080874655186907658921324671240698349190607853230816198597173698519535366048509822423928356702861328125 : Int) = (166388783094011223455491216841016387001892130091655801028783817720783815478872082759912549352206014465607912304241636734943 : Int) * 5250261653242160765314225 * 175523701985842270486434502272439863119844516219172795458680854605233793507764176099639002794902734375 := rfl
  have hBridge23 : ((q11EdgeS002G036082F03LogY ^ 2) * q11EdgeS002G036082F03LogH1) = N3.frac (166388783094011223455491216841016387001892130091655801028783817720783815478872082759912549352206014465607912304241636734943) (307181787257124191881686080874655186907658921324671240698349190607853230816198597173698519535366048509822423928356702861328125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (307181787257124191881686080874655186907658921324671240698349190607853230816198597173698519535366048509822423928356702861328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (307181787257124191881686080874655186907658921324671240698349190607853230816198597173698519535366048509822423928356702861328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 307181787257124191881686080874655186907658921324671240698349190607853230816198597173698519535366048509822423928356702861328125 + (166388783094011223455491216841016387001892130091655801028783817720783815478872082759912549352206014465607912304241636734943 : Int) * 1) * (307181787257124191881686080874655186907658921324671240698349190607853230816198597173698519535366048509822423928356702861328125 : Int) = (307348176040218203105141572091496203294660813454762896499377974425574014631677469256458432084718254524288031840660944498063068 : Int) * 1 * 307181787257124191881686080874655186907658921324671240698349190607853230816198597173698519535366048509822423928356702861328125 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G036082F03LogY ^ 2) * q11EdgeS002G036082F03LogH1)) = N3.frac (307348176040218203105141572091496203294660813454762896499377974425574014631677469256458432084718254524288031840660944498063068) (307181787257124191881686080874655186907658921324671240698349190607853230816198597173698519535366048509822423928356702861328125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (307181787257124191881686080874655186907658921324671240698349190607853230816198597173698519535366048509822423928356702861328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (307181787257124191881686080874655186907658921324671240698349190607853230816198597173698519535366048509822423928356702861328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (307348176040218203105141572091496203294660813454762896499377974425574014631677469256458432084718254524288031840660944498063068 : Int) * 307181787257124191881686080874655186907658921324671240698349190607853230816198597173698519535366048509822423928356702861328125 = (307348176040218203105141572091496203294660813454762896499377974425574014631677469256458432084718254524288031840660944498063068 : Int) * 307181787257124191881686080874655186907658921324671240698349190607853230816198597173698519535366048509822423928356702861328125 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G036082F03LogY ^ 2) * q11EdgeS002G036082F03LogH1)) = q11EdgeS002G036082F03LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G036082F03LogY ^ 2) 0 5 q11EdgeS002G036082F03LogH1 q11EdgeS002G036082F03LogH0 q11EdgeS002G036082F03LogH1_exact hBridge32
theorem q11EdgeS002G036082F03LogP0_exact : (q11EdgeS002G036082F03LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G036082F03LogP0 := by
  have hBridge1 : q11EdgeS002G036082F03LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G036082F03LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G036082F03LogP1_exact : (q11EdgeS002G036082F03LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G036082F03LogP1 := by
  have hBridge1 : q11EdgeS002G036082F03LogP1 = N3.frac (8523294192048601408689) (5250261653242160765314225) := rfl
  have hBridge2 : q11EdgeS002G036082F03LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G036082F03LogY = N3.frac (92321688633) (2291344944185) := rfl
  have hInt4 : (2291344944185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2291344944185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5250261653242160765314225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (92321688633 : Int) * (92321688633 : Int) * (5250261653242160765314225 : Int) = (8523294192048601408689 : Int) * 2291344944185 * 2291344944185 := rfl
  have hBridge8 : (q11EdgeS002G036082F03LogY * q11EdgeS002G036082F03LogY) = N3.frac (8523294192048601408689) (5250261653242160765314225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G036082F03LogY ^ 2) = (q11EdgeS002G036082F03LogY * q11EdgeS002G036082F03LogY) := pow_two q11EdgeS002G036082F03LogY
  have hBridge10 : (q11EdgeS002G036082F03LogY ^ 2) = N3.frac (8523294192048601408689) (5250261653242160765314225) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5250261653242160765314225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5250261653242160765314225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (8523294192048601408689 : Int) * (5250261653242160765314225 : Int) = (8523294192048601408689 : Int) * 1 * 5250261653242160765314225 := rfl
  have hBridge15 : (q11EdgeS002G036082F03LogP0 * (q11EdgeS002G036082F03LogY ^ 2)) = N3.frac (8523294192048601408689) (5250261653242160765314225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5250261653242160765314225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5250261653242160765314225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8523294192048601408689 : Int) * 5250261653242160765314225 = (8523294192048601408689 : Int) * 5250261653242160765314225 := rfl
  have hBridge19 : (q11EdgeS002G036082F03LogP0 * (q11EdgeS002G036082F03LogY ^ 2)) = q11EdgeS002G036082F03LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G036082F03LogY ^ 2) 0 q11EdgeS002G036082F03LogP0 q11EdgeS002G036082F03LogP1 q11EdgeS002G036082F03LogP0_exact hBridge19
theorem q11EdgeS002G036082F03LogP2_exact : (q11EdgeS002G036082F03LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G036082F03LogP2 := by
  have hBridge1 : q11EdgeS002G036082F03LogP2 = N3.frac (72646543884209421072806306165502555204698721) (27565247427505107169039457862085421157862987350625) := rfl
  have hBridge2 : q11EdgeS002G036082F03LogP1 = N3.frac (8523294192048601408689) (5250261653242160765314225) := rfl
  have hBridge3 : q11EdgeS002G036082F03LogY = N3.frac (92321688633) (2291344944185) := rfl
  have hInt4 : (2291344944185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2291344944185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5250261653242160765314225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (92321688633 : Int) * (92321688633 : Int) * (5250261653242160765314225 : Int) = (8523294192048601408689 : Int) * 2291344944185 * 2291344944185 := rfl
  have hBridge8 : (q11EdgeS002G036082F03LogY * q11EdgeS002G036082F03LogY) = N3.frac (8523294192048601408689) (5250261653242160765314225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G036082F03LogY ^ 2) = (q11EdgeS002G036082F03LogY * q11EdgeS002G036082F03LogY) := pow_two q11EdgeS002G036082F03LogY
  have hBridge10 : (q11EdgeS002G036082F03LogY ^ 2) = N3.frac (8523294192048601408689) (5250261653242160765314225) := hBridge9.trans hBridge8
  have hInt11 : (5250261653242160765314225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5250261653242160765314225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (27565247427505107169039457862085421157862987350625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (8523294192048601408689 : Int) * (8523294192048601408689 : Int) * (27565247427505107169039457862085421157862987350625 : Int) = (72646543884209421072806306165502555204698721 : Int) * 5250261653242160765314225 * 5250261653242160765314225 := rfl
  have hBridge15 : (q11EdgeS002G036082F03LogP1 * (q11EdgeS002G036082F03LogY ^ 2)) = N3.frac (72646543884209421072806306165502555204698721) (27565247427505107169039457862085421157862987350625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (27565247427505107169039457862085421157862987350625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (27565247427505107169039457862085421157862987350625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (72646543884209421072806306165502555204698721 : Int) * 27565247427505107169039457862085421157862987350625 = (72646543884209421072806306165502555204698721 : Int) * 27565247427505107169039457862085421157862987350625 := rfl
  have hBridge19 : (q11EdgeS002G036082F03LogP1 * (q11EdgeS002G036082F03LogY ^ 2)) = q11EdgeS002G036082F03LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G036082F03LogY ^ 2) 1 q11EdgeS002G036082F03LogP1 q11EdgeS002G036082F03LogP2 q11EdgeS002G036082F03LogP1_exact hBridge19
theorem q11EdgeS002G036082F03LogP3_exact : (q11EdgeS002G036082F03LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G036082F03LogP3 := by
  have hBridge1 : q11EdgeS002G036082F03LogP3 = N3.frac (619187865560686003510692234048625267647454029967705778592436586769) (144724761530762183044383863123585821046742195644659581328467170428375140625) := rfl
  have hBridge2 : q11EdgeS002G036082F03LogP2 = N3.frac (72646543884209421072806306165502555204698721) (27565247427505107169039457862085421157862987350625) := rfl
  have hBridge3 : q11EdgeS002G036082F03LogY = N3.frac (92321688633) (2291344944185) := rfl
  have hInt4 : (2291344944185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2291344944185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5250261653242160765314225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (92321688633 : Int) * (92321688633 : Int) * (5250261653242160765314225 : Int) = (8523294192048601408689 : Int) * 2291344944185 * 2291344944185 := rfl
  have hBridge8 : (q11EdgeS002G036082F03LogY * q11EdgeS002G036082F03LogY) = N3.frac (8523294192048601408689) (5250261653242160765314225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G036082F03LogY ^ 2) = (q11EdgeS002G036082F03LogY * q11EdgeS002G036082F03LogY) := pow_two q11EdgeS002G036082F03LogY
  have hBridge10 : (q11EdgeS002G036082F03LogY ^ 2) = N3.frac (8523294192048601408689) (5250261653242160765314225) := hBridge9.trans hBridge8
  have hInt11 : (27565247427505107169039457862085421157862987350625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5250261653242160765314225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (144724761530762183044383863123585821046742195644659581328467170428375140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (72646543884209421072806306165502555204698721 : Int) * (8523294192048601408689 : Int) * (144724761530762183044383863123585821046742195644659581328467170428375140625 : Int) = (619187865560686003510692234048625267647454029967705778592436586769 : Int) * 27565247427505107169039457862085421157862987350625 * 5250261653242160765314225 := rfl
  have hBridge15 : (q11EdgeS002G036082F03LogP2 * (q11EdgeS002G036082F03LogY ^ 2)) = N3.frac (619187865560686003510692234048625267647454029967705778592436586769) (144724761530762183044383863123585821046742195644659581328467170428375140625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (144724761530762183044383863123585821046742195644659581328467170428375140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (144724761530762183044383863123585821046742195644659581328467170428375140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (619187865560686003510692234048625267647454029967705778592436586769 : Int) * 144724761530762183044383863123585821046742195644659581328467170428375140625 = (619187865560686003510692234048625267647454029967705778592436586769 : Int) * 144724761530762183044383863123585821046742195644659581328467170428375140625 := rfl
  have hBridge19 : (q11EdgeS002G036082F03LogP2 * (q11EdgeS002G036082F03LogY ^ 2)) = q11EdgeS002G036082F03LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G036082F03LogY ^ 2) 2 q11EdgeS002G036082F03LogP2 q11EdgeS002G036082F03LogP3 q11EdgeS002G036082F03LogP2_exact hBridge19
theorem q11EdgeS002G036082F03LogP4_exact : (q11EdgeS002G036082F03LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G036082F03LogP4 := by
  have hBridge1 : q11EdgeS002G036082F03LogP4 = N3.frac (5277520338320365239767759216953977631372286114942286533122553217153599703365876379035841) (759842865739576928512703473040865208311015221728020759561388980975038067133178251513588756687890625) := rfl
  have hBridge2 : q11EdgeS002G036082F03LogP3 = N3.frac (619187865560686003510692234048625267647454029967705778592436586769) (144724761530762183044383863123585821046742195644659581328467170428375140625) := rfl
  have hBridge3 : q11EdgeS002G036082F03LogY = N3.frac (92321688633) (2291344944185) := rfl
  have hInt4 : (2291344944185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2291344944185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5250261653242160765314225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (92321688633 : Int) * (92321688633 : Int) * (5250261653242160765314225 : Int) = (8523294192048601408689 : Int) * 2291344944185 * 2291344944185 := rfl
  have hBridge8 : (q11EdgeS002G036082F03LogY * q11EdgeS002G036082F03LogY) = N3.frac (8523294192048601408689) (5250261653242160765314225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G036082F03LogY ^ 2) = (q11EdgeS002G036082F03LogY * q11EdgeS002G036082F03LogY) := pow_two q11EdgeS002G036082F03LogY
  have hBridge10 : (q11EdgeS002G036082F03LogY ^ 2) = N3.frac (8523294192048601408689) (5250261653242160765314225) := hBridge9.trans hBridge8
  have hInt11 : (144724761530762183044383863123585821046742195644659581328467170428375140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5250261653242160765314225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (759842865739576928512703473040865208311015221728020759561388980975038067133178251513588756687890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (619187865560686003510692234048625267647454029967705778592436586769 : Int) * (8523294192048601408689 : Int) * (759842865739576928512703473040865208311015221728020759561388980975038067133178251513588756687890625 : Int) = (5277520338320365239767759216953977631372286114942286533122553217153599703365876379035841 : Int) * 144724761530762183044383863123585821046742195644659581328467170428375140625 * 5250261653242160765314225 := rfl
  have hBridge15 : (q11EdgeS002G036082F03LogP3 * (q11EdgeS002G036082F03LogY ^ 2)) = N3.frac (5277520338320365239767759216953977631372286114942286533122553217153599703365876379035841) (759842865739576928512703473040865208311015221728020759561388980975038067133178251513588756687890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (759842865739576928512703473040865208311015221728020759561388980975038067133178251513588756687890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (759842865739576928512703473040865208311015221728020759561388980975038067133178251513588756687890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (5277520338320365239767759216953977631372286114942286533122553217153599703365876379035841 : Int) * 759842865739576928512703473040865208311015221728020759561388980975038067133178251513588756687890625 = (5277520338320365239767759216953977631372286114942286533122553217153599703365876379035841 : Int) * 759842865739576928512703473040865208311015221728020759561388980975038067133178251513588756687890625 := rfl
  have hBridge19 : (q11EdgeS002G036082F03LogP3 * (q11EdgeS002G036082F03LogY ^ 2)) = q11EdgeS002G036082F03LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G036082F03LogY ^ 2) 3 q11EdgeS002G036082F03LogP3 q11EdgeS002G036082F03LogP4 q11EdgeS002G036082F03LogP3_exact hBridge19
theorem q11EdgeS002G036082F03LogP5_exact : (q11EdgeS002G036082F03LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G036082F03LogP5 := by
  have hBridge1 : q11EdgeS002G036082F03LogP5 = N3.frac (44981858448024339006258447181548007817922250117816323888343823557420621267821330856896968281929644380219822449) (3989373860482132362099819232138379050748817160060665463614924553348743257353228534723357396563195435192499012056580556640625) := rfl
  have hBridge2 : q11EdgeS002G036082F03LogP4 = N3.frac (5277520338320365239767759216953977631372286114942286533122553217153599703365876379035841) (759842865739576928512703473040865208311015221728020759561388980975038067133178251513588756687890625) := rfl
  have hBridge3 : q11EdgeS002G036082F03LogY = N3.frac (92321688633) (2291344944185) := rfl
  have hInt4 : (2291344944185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2291344944185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5250261653242160765314225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (92321688633 : Int) * (92321688633 : Int) * (5250261653242160765314225 : Int) = (8523294192048601408689 : Int) * 2291344944185 * 2291344944185 := rfl
  have hBridge8 : (q11EdgeS002G036082F03LogY * q11EdgeS002G036082F03LogY) = N3.frac (8523294192048601408689) (5250261653242160765314225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G036082F03LogY ^ 2) = (q11EdgeS002G036082F03LogY * q11EdgeS002G036082F03LogY) := pow_two q11EdgeS002G036082F03LogY
  have hBridge10 : (q11EdgeS002G036082F03LogY ^ 2) = N3.frac (8523294192048601408689) (5250261653242160765314225) := hBridge9.trans hBridge8
  have hInt11 : (759842865739576928512703473040865208311015221728020759561388980975038067133178251513588756687890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5250261653242160765314225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3989373860482132362099819232138379050748817160060665463614924553348743257353228534723357396563195435192499012056580556640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5277520338320365239767759216953977631372286114942286533122553217153599703365876379035841 : Int) * (8523294192048601408689 : Int) * (3989373860482132362099819232138379050748817160060665463614924553348743257353228534723357396563195435192499012056580556640625 : Int) = (44981858448024339006258447181548007817922250117816323888343823557420621267821330856896968281929644380219822449 : Int) * 759842865739576928512703473040865208311015221728020759561388980975038067133178251513588756687890625 * 5250261653242160765314225 := rfl
  have hBridge15 : (q11EdgeS002G036082F03LogP4 * (q11EdgeS002G036082F03LogY ^ 2)) = N3.frac (44981858448024339006258447181548007817922250117816323888343823557420621267821330856896968281929644380219822449) (3989373860482132362099819232138379050748817160060665463614924553348743257353228534723357396563195435192499012056580556640625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3989373860482132362099819232138379050748817160060665463614924553348743257353228534723357396563195435192499012056580556640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3989373860482132362099819232138379050748817160060665463614924553348743257353228534723357396563195435192499012056580556640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (44981858448024339006258447181548007817922250117816323888343823557420621267821330856896968281929644380219822449 : Int) * 3989373860482132362099819232138379050748817160060665463614924553348743257353228534723357396563195435192499012056580556640625 = (44981858448024339006258447181548007817922250117816323888343823557420621267821330856896968281929644380219822449 : Int) * 3989373860482132362099819232138379050748817160060665463614924553348743257353228534723357396563195435192499012056580556640625 := rfl
  have hBridge19 : (q11EdgeS002G036082F03LogP4 * (q11EdgeS002G036082F03LogY ^ 2)) = q11EdgeS002G036082F03LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G036082F03LogY ^ 2) 4 q11EdgeS002G036082F03LogP4 q11EdgeS002G036082F03LogP5 q11EdgeS002G036082F03LogP4_exact hBridge19
theorem q11EdgeS002G036082F03LogP6_exact : (q11EdgeS002G036082F03LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G036082F03LogP6 := by
  have hBridge1 : q11EdgeS002G036082F03LogP6 = N3.frac (383393612857598164212704852678089155523896242844387795497114237383568951525116331259213982725387092628388185182900411906502865859361) (20945256600135981459581908915675383992822213825582864580825870408133191860384580698368680849819914511379422991606843131480396712396823605488525390625) := rfl
  have hBridge2 : q11EdgeS002G036082F03LogP5 = N3.frac (44981858448024339006258447181548007817922250117816323888343823557420621267821330856896968281929644380219822449) (3989373860482132362099819232138379050748817160060665463614924553348743257353228534723357396563195435192499012056580556640625) := rfl
  have hBridge3 : q11EdgeS002G036082F03LogY = N3.frac (92321688633) (2291344944185) := rfl
  have hInt4 : (2291344944185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2291344944185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5250261653242160765314225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (92321688633 : Int) * (92321688633 : Int) * (5250261653242160765314225 : Int) = (8523294192048601408689 : Int) * 2291344944185 * 2291344944185 := rfl
  have hBridge8 : (q11EdgeS002G036082F03LogY * q11EdgeS002G036082F03LogY) = N3.frac (8523294192048601408689) (5250261653242160765314225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G036082F03LogY ^ 2) = (q11EdgeS002G036082F03LogY * q11EdgeS002G036082F03LogY) := pow_two q11EdgeS002G036082F03LogY
  have hBridge10 : (q11EdgeS002G036082F03LogY ^ 2) = N3.frac (8523294192048601408689) (5250261653242160765314225) := hBridge9.trans hBridge8
  have hInt11 : (3989373860482132362099819232138379050748817160060665463614924553348743257353228534723357396563195435192499012056580556640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5250261653242160765314225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (20945256600135981459581908915675383992822213825582864580825870408133191860384580698368680849819914511379422991606843131480396712396823605488525390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (44981858448024339006258447181548007817922250117816323888343823557420621267821330856896968281929644380219822449 : Int) * (8523294192048601408689 : Int) * (20945256600135981459581908915675383992822213825582864580825870408133191860384580698368680849819914511379422991606843131480396712396823605488525390625 : Int) = (383393612857598164212704852678089155523896242844387795497114237383568951525116331259213982725387092628388185182900411906502865859361 : Int) * 3989373860482132362099819232138379050748817160060665463614924553348743257353228534723357396563195435192499012056580556640625 * 5250261653242160765314225 := rfl
  have hBridge15 : (q11EdgeS002G036082F03LogP5 * (q11EdgeS002G036082F03LogY ^ 2)) = N3.frac (383393612857598164212704852678089155523896242844387795497114237383568951525116331259213982725387092628388185182900411906502865859361) (20945256600135981459581908915675383992822213825582864580825870408133191860384580698368680849819914511379422991606843131480396712396823605488525390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (20945256600135981459581908915675383992822213825582864580825870408133191860384580698368680849819914511379422991606843131480396712396823605488525390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (20945256600135981459581908915675383992822213825582864580825870408133191860384580698368680849819914511379422991606843131480396712396823605488525390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (383393612857598164212704852678089155523896242844387795497114237383568951525116331259213982725387092628388185182900411906502865859361 : Int) * 20945256600135981459581908915675383992822213825582864580825870408133191860384580698368680849819914511379422991606843131480396712396823605488525390625 = (383393612857598164212704852678089155523896242844387795497114237383568951525116331259213982725387092628388185182900411906502865859361 : Int) * 20945256600135981459581908915675383992822213825582864580825870408133191860384580698368680849819914511379422991606843131480396712396823605488525390625 := rfl
  have hBridge19 : (q11EdgeS002G036082F03LogP5 * (q11EdgeS002G036082F03LogY ^ 2)) = q11EdgeS002G036082F03LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G036082F03LogY ^ 2) 5 q11EdgeS002G036082F03LogP5 q11EdgeS002G036082F03LogP6 q11EdgeS002G036082F03LogP5_exact hBridge19
def q11EdgeS002G036082F03LogPositive : QI := ⟨((1949633413507 : Rat) / 549755813888), ((487408353377 : Rat) / 137438953472)⟩
theorem q11EdgeS002G036082F03LogPositive_exact : logPos q11EdgeS002G036082F03LogArgument q11EdgeS002G036082F03LogK = q11EdgeS002G036082F03LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G036082F03LogArgument q11EdgeS002G036082F03LogK q11EdgeS002G036082F03LogDown q11EdgeS002G036082F03LogUp q11EdgeS002G036082F03LogY q11EdgeS002G036082F03LogH0 q11EdgeS002G036082F03LogP6 q11EdgeS002G036082F03LogPositive
    q11EdgeS002G036082F03LogDown_exact q11EdgeS002G036082F03LogUp_exact q11EdgeS002G036082F03LogY_exact q11EdgeS002G036082F03LogH0_exact q11EdgeS002G036082F03LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G036082F03LogDown = N3.frac (1191833316409) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G036082F03LogUp = N3.frac (595916658205) (549755813888) := rfl
  have hBridge6 : q11EdgeS002G036082F03LogY = N3.frac (92321688633) (2291344944185) := rfl
  have hBridge7 : q11EdgeS002G036082F03LogH0 = N3.frac (307348176040218203105141572091496203294660813454762896499377974425574014631677469256458432084718254524288031840660944498063068) (307181787257124191881686080874655186907658921324671240698349190607853230816198597173698519535366048509822423928356702861328125) := rfl
  have hBridge8 : q11EdgeS002G036082F03LogP6 = N3.frac (383393612857598164212704852678089155523896242844387795497114237383568951525116331259213982725387092628388185182900411906502865859361) (20945256600135981459581908915675383992822213825582864580825870408133191860384580698368680849819914511379422991606843131480396712396823605488525390625) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1191833316409 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1191833316408 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G036082F03LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (2291344944185 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2291344944184 rfl
  have hInt15 : (0 : Int) * 2291344944185 ≤ (92321688633 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 92321688633 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS002G036082F03LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2291344944185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (307181787257124191881686080874655186907658921324671240698349190607853230816198597173698519535366048509822423928356702861328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (703859435177323775690755223105428185226050473831696130281433626574991387387214496634843532994780450556283064380381897756560522373095703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (92321688633 : Int) * (307348176040218203105141572091496203294660813454762896499377974425574014631677469256458432084718254524288031840660944498063068 : Int) * (703859435177323775690755223105428185226050473831696130281433626574991387387214496634843532994780450556283064380381897756560522373095703125 : Int) = (28374902610305495832451633980015235067671344371117117161456779033096081211121513495176185391232735771722563211601889586873873035492706044 : Int) * 2291344944185 * 307181787257124191881686080874655186907658921324671240698349190607853230816198597173698519535366048509822423928356702861328125 := rfl
  have hBridge21 : (q11EdgeS002G036082F03LogY * q11EdgeS002G036082F03LogH0) = N3.frac (28374902610305495832451633980015235067671344371117117161456779033096081211121513495176185391232735771722563211601889586873873035492706044) (703859435177323775690755223105428185226050473831696130281433626574991387387214496634843532994780450556283064380381897756560522373095703125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (703859435177323775690755223105428185226050473831696130281433626574991387387214496634843532994780450556283064380381897756560522373095703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (703859435177323775690755223105428185226050473831696130281433626574991387387214496634843532994780450556283064380381897756560522373095703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (28374902610305495832451633980015235067671344371117117161456779033096081211121513495176185391232735771722563211601889586873873035492706044 : Int) * (703859435177323775690755223105428185226050473831696130281433626574991387387214496634843532994780450556283064380381897756560522373095703125 : Int) = (56749805220610991664903267960030470135342688742234234322913558066192162422243026990352370782465471543445126423203779173747746070985412088 : Int) * 1 * 703859435177323775690755223105428185226050473831696130281433626574991387387214496634843532994780450556283064380381897756560522373095703125 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS002G036082F03LogY * q11EdgeS002G036082F03LogH0)) = N3.frac (56749805220610991664903267960030470135342688742234234322913558066192162422243026990352370782465471543445126423203779173747746070985412088) (703859435177323775690755223105428185226050473831696130281433626574991387387214496634843532994780450556283064380381897756560522373095703125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2291344944185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (20945256600135981459581908915675383992822213825582864580825870408133191860384580698368680849819914511379422991606843131480396712396823605488525390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (47992807815379083300915903917823966606611657978808304168044867451527991673378803372938213342382690383378155522060887698566000221388557281889395670839595947265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (92321688633 : Int) * (383393612857598164212704852678089155523896242844387795497114237383568951525116331259213982725387092628388185182900411906502865859361 : Int) * (47992807815379083300915903917823966606611657978808304168044867451527991673378803372938213342382690383378155522060887698566000221388557281889395670839595947265625 : Int) = (35395545750120123084677740991674683197691060922878124327389860073757101332988060413616438125493027910035183609111675983879603489790092210343513 : Int) * 2291344944185 * 20945256600135981459581908915675383992822213825582864580825870408133191860384580698368680849819914511379422991606843131480396712396823605488525390625 := rfl
  have hBridge31 : (q11EdgeS002G036082F03LogY * q11EdgeS002G036082F03LogP6) = N3.frac (35395545750120123084677740991674683197691060922878124327389860073757101332988060413616438125493027910035183609111675983879603489790092210343513) (47992807815379083300915903917823966606611657978808304168044867451527991673378803372938213342382690383378155522060887698566000221388557281889395670839595947265625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2291344944185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2291344944185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (5250261653242160765314225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (92321688633 : Int) * (92321688633 : Int) * (5250261653242160765314225 : Int) = (8523294192048601408689 : Int) * 2291344944185 * 2291344944185 := rfl
  have hBridge36 : (q11EdgeS002G036082F03LogY * q11EdgeS002G036082F03LogY) = N3.frac (8523294192048601408689) (5250261653242160765314225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS002G036082F03LogY ^ 2) = (q11EdgeS002G036082F03LogY * q11EdgeS002G036082F03LogY) := pow_two q11EdgeS002G036082F03LogY
  have hBridge38 : (q11EdgeS002G036082F03LogY ^ 2) = N3.frac (8523294192048601408689) (5250261653242160765314225) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (5250261653242160765314225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (5250261653242160765314225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 5250261653242160765314225 - (8523294192048601408689 : Int) * 1) * (5250261653242160765314225 : Int) = (5241738359050112163905536 : Int) * 1 * 5250261653242160765314225 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS002G036082F03LogY ^ 2)) = N3.frac (5241738359050112163905536) (5250261653242160765314225) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (47992807815379083300915903917823966606611657978808304168044867451527991673378803372938213342382690383378155522060887698566000221388557281889395670839595947265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5250261653242160765314225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (47914896113614596381597498897081164227226105972293069694231040764277991820276966152912875335093762746673140475404750236507569697110559143270119217561600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (5241738359050112163905536 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (35395545750120123084677740991674683197691060922878124327389860073757101332988060413616438125493027910035183609111675983879603489790092210343513 : Int) * 5250261653242160765314225 * (47914896113614596381597498897081164227226105972293069694231040764277991820276966152912875335093762746673140475404750236507569697110559143270119217561600000000000 : Int) = (35395545750120123084677740991674683197691060922878124327389860073757101332988060413616438125493027910035183609111675983879603489790092210343513 : Int) * 47992807815379083300915903917823966606611657978808304168044867451527991673378803372938213342382690383378155522060887698566000221388557281889395670839595947265625 * (5241738359050112163905536 : Int) := rfl
  have hBridge49 : ((q11EdgeS002G036082F03LogY * q11EdgeS002G036082F03LogP6) / ((1 : Rat) - (q11EdgeS002G036082F03LogY ^ 2))) = N3.frac (35395545750120123084677740991674683197691060922878124327389860073757101332988060413616438125493027910035183609111675983879603489790092210343513) (47914896113614596381597498897081164227226105972293069694231040764277991820276966152912875335093762746673140475404750236507569697110559143270119217561600000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (47914896113614596381597498897081164227226105972293069694231040764277991820276966152912875335093762746673140475404750236507569697110559143270119217561600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (23957448056807298190798749448540582113613052986146534847115520382138995910138483076456437667546881373336570237702375118253784848555279571635059608780800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (35395545750120123084677740991674683197691060922878124327389860073757101332988060413616438125493027910035183609111675983879603489790092210343513 : Int) * (23957448056807298190798749448540582113613052986146534847115520382138995910138483076456437667546881373336570237702375118253784848555279571635059608780800000000000 : Int) = (35395545750120123084677740991674683197691060922878124327389860073757101332988060413616438125493027910035183609111675983879603489790092210343513 : Int) * 1 * 47914896113614596381597498897081164227226105972293069694231040764277991820276966152912875335093762746673140475404750236507569697110559143270119217561600000000000 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS002G036082F03LogY * q11EdgeS002G036082F03LogP6) / ((1 : Rat) - (q11EdgeS002G036082F03LogY ^ 2)))) = N3.frac (35395545750120123084677740991674683197691060922878124327389860073757101332988060413616438125493027910035183609111675983879603489790092210343513) (23957448056807298190798749448540582113613052986146534847115520382138995910138483076456437667546881373336570237702375118253784848555279571635059608780800000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge60 : (q11EdgeS002G036082F03LogK : Rat) = (5 : Rat) := by simp only [q11EdgeS002G036082F03LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS002G036082F03LogK : Rat) = N3.frac (5) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (5 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS002G036082F03LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((595916658205 : Int) * 1099511627776 - (1191833316409 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge70 : (q11EdgeS002G036082F03LogUp - q11EdgeS002G036082F03LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1191833316409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1191833316409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 1099511627776 * (1191833316409 : Int) = (1 : Int) * 1099511627776 * (1191833316409 : Int) := rfl
  have hBridge76 : ((q11EdgeS002G036082F03LogUp - q11EdgeS002G036082F03LogDown) / q11EdgeS002G036082F03LogDown) = N3.frac (1) (1191833316409) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (703859435177323775690755223105428185226050473831696130281433626574991387387214496634843532994780450556283064380381897756560522373095703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (23957448056807298190798749448540582113613052986146534847115520382138995910138483076456437667546881373336570237702375118253784848555279571635059608780800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (1844723500374161960691503707537624822748205079933283183227895069424702685080663196887145700401109865746915908303082884105541433338756527015899589876121600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((56749805220610991664903267960030470135342688742234234322913558066192162422243026990352370782465471543445126423203779173747746070985412088 : Int) * 23957448056807298190798749448540582113613052986146534847115520382138995910138483076456437667546881373336570237702375118253784848555279571635059608780800000000000 - (35395545750120123084677740991674683197691060922878124327389860073757101332988060413616438125493027910035183609111675983879603489790092210343513 : Int) * 703859435177323775690755223105428185226050473831696130281433626574991387387214496634843532994780450556283064380381897756560522373095703125) * (1844723500374161960691503707537624822748205079933283183227895069424702685080663196887145700401109865746915908303082884105541433338756527015899589876121600000000000 : Int) = (148733815446749471258430594383101453984186575266154256826286895880480015442174008093331021481110501103095427269456527909910465665905389851751807845818836035809083 : Int) * 703859435177323775690755223105428185226050473831696130281433626574991387387214496634843532994780450556283064380381897756560522373095703125 * 23957448056807298190798749448540582113613052986146534847115520382138995910138483076456437667546881373336570237702375118253784848555279571635059608780800000000000 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS002G036082F03LogY * q11EdgeS002G036082F03LogH0)) - ((2 : Rat) * ((q11EdgeS002G036082F03LogY * q11EdgeS002G036082F03LogP6) / ((1 : Rat) - (q11EdgeS002G036082F03LogY ^ 2))))) = N3.frac (148733815446749471258430594383101453984186575266154256826286895880480015442174008093331021481110501103095427269456527909910465665905389851751807845818836035809083) (1844723500374161960691503707537624822748205079933283183227895069424702685080663196887145700401109865746915908303082884105541433338756527015899589876121600000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (5 : Int) * (693147180559945309417 : Int) * (200000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS002G036082F03LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (1844723500374161960691503707537624822748205079933283183227895069424702685080663196887145700401109865746915908303082884105541433338756527015899589876121600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (3602975586668285079475593178784423481930088046744693717241982557470122431798170306420206446095917706536945133404458758018635611989758841827928886476800000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((148733815446749471258430594383101453984186575266154256826286895880480015442174008093331021481110501103095427269456527909910465665905389851751807845818836035809083 : Int) * 200000000000000000000 + (693147180559945309417 : Int) * 1844723500374161960691503707537624822748205079933283183227895069424702685080663196887145700401109865746915908303082884105541433338756527015899589876121600000000000) * (3602975586668285079475593178784423481930088046744693717241982557470122431798170306420206446095917706536945133404458758018635611989758841827928886476800000000000000000000 : Int) = (12777457580921615950918888653001417142411264871227188981696382945634368174464339943862291876590951786858721540792772950139202197075901353058580862821291202305059830194503 : Int) * 1844723500374161960691503707537624822748205079933283183227895069424702685080663196887145700401109865746915908303082884105541433338756527015899589876121600000000000 * 200000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS002G036082F03LogY * q11EdgeS002G036082F03LogH0)) - ((2 : Rat) * ((q11EdgeS002G036082F03LogY * q11EdgeS002G036082F03LogP6) / ((1 : Rat) - (q11EdgeS002G036082F03LogY ^ 2))))) + ((q11EdgeS002G036082F03LogK : Rat) * L2.lo)) = N3.frac (12777457580921615950918888653001417142411264871227188981696382945634368174464339943862291876590951786858721540792772950139202197075901353058580862821291202305059830194503) (3602975586668285079475593178784423481930088046744693717241982557470122431798170306420206446095917706536945133404458758018635611989758841827928886476800000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (703859435177323775690755223105428185226050473831696130281433626574991387387214496634843532994780450556283064380381897756560522373095703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (23957448056807298190798749448540582113613052986146534847115520382138995910138483076456437667546881373336570237702375118253784848555279571635059608780800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (368944700074832392138300741507524964549641015986656636645579013884940537016132639377429140080221973149383181660616576821108286667751305403179917975224320000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((56749805220610991664903267960030470135342688742234234322913558066192162422243026990352370782465471543445126423203779173747746070985412088 : Int) * 23957448056807298190798749448540582113613052986146534847115520382138995910138483076456437667546881373336570237702375118253784848555279571635059608780800000000000 + (35395545750120123084677740991674683197691060922878124327389860073757101332988060413616438125493027910035183609111675983879603489790092210343513 : Int) * 703859435177323775690755223105428185226050473831696130281433626574991387387214496634843532994780450556283064380381897756560522373095703125) * (368944700074832392138300741507524964549641015986656636645579013884940537016132639377429140080221973149383181660616576821108286667751305403179917975224320000000000 : Int) = (29746763089349895341868927980320081804911737596811093854142055600742232372042491890384925352254360960005379719076565211065748293820698273842149054698607285742017 : Int) * 703859435177323775690755223105428185226050473831696130281433626574991387387214496634843532994780450556283064380381897756560522373095703125 * 23957448056807298190798749448540582113613052986146534847115520382138995910138483076456437667546881373336570237702375118253784848555279571635059608780800000000000 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS002G036082F03LogY * q11EdgeS002G036082F03LogH0)) + ((2 : Rat) * ((q11EdgeS002G036082F03LogY * q11EdgeS002G036082F03LogP6) / ((1 : Rat) - (q11EdgeS002G036082F03LogY ^ 2))))) = N3.frac (29746763089349895341868927980320081804911737596811093854142055600742232372042491890384925352254360960005379719076565211065748293820698273842149054698607285742017) (368944700074832392138300741507524964549641015986656636645579013884940537016132639377429140080221973149383181660616576821108286667751305403179917975224320000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (368944700074832392138300741507524964549641015986656636645579013884940537016132639377429140080221973149383181660616576821108286667751305403179917975224320000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1191833316409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (368944700074832392138300741507524964549641015986656636645579013884940537016132639377429140080221973149383181660616576821108286667751305403179917975224320000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((29746763089349895341868927980320081804911737596811093854142055600742232372042491890384925352254360960005379719076565211065748293820698273842149054698607285742017 : Int) * 1191833316409 + (1 : Int) * 368944700074832392138300741507524964549641015986656636645579013884940537016132639377429140080221973149383181660616576821108286667751305403179917975224320000000000) * (368944700074832392138300741507524964549641015986656636645579013884940537016132639377429140080221973149383181660616576821108286667751305403179917975224320000000000 : Int) = (29746763089659455995187854068245333234572306952650839610542945322369728072741040575216644074976537474902242845997717801794186335917834218857150383871087285742017 : Int) * 368944700074832392138300741507524964549641015986656636645579013884940537016132639377429140080221973149383181660616576821108286667751305403179917975224320000000000 * 1191833316409 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS002G036082F03LogY * q11EdgeS002G036082F03LogH0)) + ((2 : Rat) * ((q11EdgeS002G036082F03LogY * q11EdgeS002G036082F03LogP6) / ((1 : Rat) - (q11EdgeS002G036082F03LogY ^ 2))))) + ((q11EdgeS002G036082F03LogUp - q11EdgeS002G036082F03LogDown) / q11EdgeS002G036082F03LogDown)) = N3.frac (29746763089659455995187854068245333234572306952650839610542945322369728072741040575216644074976537474902242845997717801794186335917834218857150383871087285742017) (368944700074832392138300741507524964549641015986656636645579013884940537016132639377429140080221973149383181660616576821108286667751305403179917975224320000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (5 : Int) * (693147180559945309418 : Int) * (100000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS002G036082F03LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (368944700074832392138300741507524964549641015986656636645579013884940537016132639377429140080221973149383181660616576821108286667751305403179917975224320000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (3602975586668285079475593178784423481930088046744693717241982557470122431798170306420206446095917706536945133404458758018635611989758841827928886476800000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((29746763089659455995187854068245333234572306952650839610542945322369728072741040575216644074976537474902242845997717801794186335917834218857150383871087285742017 : Int) * 100000000000000000000 + (346573590279972654709 : Int) * 368944700074832392138300741507524964549641015986656636645579013884940537016132639377429140080221973149383181660616576821108286667751305403179917975224320000000000) * (3602975586668285079475593178784423481930088046744693717241982557470122431798170306420206446095917706536945133404458758018635611989758841827928886476800000000000000000000 : Int) = (12777457580924639014838287663665471872864648617388884421813900242765295988600415471459705377214341439702181531930541720505989395425899782087998150399866169156584244158137 : Int) * 368944700074832392138300741507524964549641015986656636645579013884940537016132639377429140080221973149383181660616576821108286667751305403179917975224320000000000 * 100000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS002G036082F03LogY * q11EdgeS002G036082F03LogH0)) + ((2 : Rat) * ((q11EdgeS002G036082F03LogY * q11EdgeS002G036082F03LogP6) / ((1 : Rat) - (q11EdgeS002G036082F03LogY ^ 2))))) + ((q11EdgeS002G036082F03LogUp - q11EdgeS002G036082F03LogDown) / q11EdgeS002G036082F03LogDown)) + ((q11EdgeS002G036082F03LogK : Rat) * L2.hi)) = N3.frac (12777457580924639014838287663665471872864648617388884421813900242765295988600415471459705377214341439702181531930541720505989395425899782087998150399866169156584244158137) (3602975586668285079475593178784423481930088046744693717241982557470122431798170306420206446095917706536945133404458758018635611989758841827928886476800000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (3602975586668285079475593178784423481930088046744693717241982557470122431798170306420206446095917706536945133404458758018635611989758841827928886476800000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (3899266827014 : Int) * 3602975586668285079475593178784423481930088046744693717241982557470122431798170306420206446095917706536945133404458758018635611989758841827928886476800000000000000000000 ≤ (12777457580921615950918888653001417142411264871227188981696382945634368174464339943862291876590951786858721540792772950139202197075901353058580862821291202305059830194503 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 968074867558356512243218374592061594262801402355652268632666690818819375534499573280645415394670564763731004987381252148829886401347825534300112269257218228148217315328 rfl
  have hInt114 : (12777457580921615950918888653001417142411264871227188981696382945634368174464339943862291876590951786858721540792772950139202197075901353058580862821291202305059830194503 : Int) * 1099511627776 < ((3899266827014 : Int)+1) * 3602975586668285079475593178784423481930088046744693717241982557470122431798170306420206446095917706536945133404458758018635611989758841827928886476800000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2634900719109928567232374804192361887667286644389041448609315866651303056263670733139561030701247141773214128417077505869805725588411016293628774207542781771851782684671 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS002G036082F03LogY * q11EdgeS002G036082F03LogH0)) - ((2 : Rat) * ((q11EdgeS002G036082F03LogY * q11EdgeS002G036082F03LogP6) / ((1 : Rat) - (q11EdgeS002G036082F03LogY ^ 2))))) + ((q11EdgeS002G036082F03LogK : Rat) * L2.lo))) = N3.frac (3899266827014) 1099511627776 := root129_rdn_cert (3899266827014 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (3602975586668285079475593178784423481930088046744693717241982557470122431798170306420206446095917706536945133404458758018635611989758841827928886476800000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((3899266827016 : Int)-1) * 3602975586668285079475593178784423481930088046744693717241982557470122431798170306420206446095917706536945133404458758018635611989758841827928886476800000000000000000000 < (12777457580924639014838287663665471872864648617388884421813900242765295988600415471459705377214341439702181531930541720505989395425899782087998150399866169156584244158137 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 688993211779372111646424568960519341759258819179134651652979647258683456846457744641986905926994630045460850267067519335548343589002637980038531157307322387831625613311 rfl
  have hInt118 : (12777457580924639014838287663665471872864648617388884421813900242765295988600415471459705377214341439702181531930541720505989395425899782087998150399866169156584244158137 : Int) * 1099511627776 ≤ (3899266827016 : Int) * 3602975586668285079475593178784423481930088046744693717241982557470122431798170306420206446095917706536945133404458758018635611989758841827928886476800000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2913982374888912967829168609823904140170829227565559065589002910211438974951712561778219540168923076491484283137391238683087268400756203847890355319492677612168374386688 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS002G036082F03LogY * q11EdgeS002G036082F03LogH0)) + ((2 : Rat) * ((q11EdgeS002G036082F03LogY * q11EdgeS002G036082F03LogP6) / ((1 : Rat) - (q11EdgeS002G036082F03LogY ^ 2))))) + ((q11EdgeS002G036082F03LogUp - q11EdgeS002G036082F03LogDown) / q11EdgeS002G036082F03LogDown)) + ((q11EdgeS002G036082F03LogK : Rat) * L2.hi))) = N3.frac (3899266827016) 1099511627776 := root129_rup_cert (3899266827016 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS002G036082F03LogPositive.lo = N3.frac (1949633413507) (549755813888) := rfl
  have hBridge121 : q11EdgeS002G036082F03LogPositive.hi = N3.frac (487408353377) (137438953472) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (3899266827014 : Int) * 549755813888 = (1949633413507 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS002G036082F03LogY * q11EdgeS002G036082F03LogH0)) - ((2 : Rat) * ((q11EdgeS002G036082F03LogY * q11EdgeS002G036082F03LogP6) / ((1 : Rat) - (q11EdgeS002G036082F03LogY ^ 2))))) + ((q11EdgeS002G036082F03LogK : Rat) * L2.lo))) = q11EdgeS002G036082F03LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (3899266827016 : Int) * 137438953472 = (487408353377 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS002G036082F03LogY * q11EdgeS002G036082F03LogH0)) + ((2 : Rat) * ((q11EdgeS002G036082F03LogY * q11EdgeS002G036082F03LogP6) / ((1 : Rat) - (q11EdgeS002G036082F03LogY ^ 2))))) + ((q11EdgeS002G036082F03LogUp - q11EdgeS002G036082F03LogDown) / q11EdgeS002G036082F03LogDown)) + ((q11EdgeS002G036082F03LogK : Rat) * L2.hi))) = q11EdgeS002G036082F03LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS002G036082F03LogValue : QI := ⟨((1949633413507 : Rat) / 549755813888), ((487408353377 : Rat) / 137438953472)⟩
theorem q11EdgeS002G036082F03LogValue_exact : logI q11EdgeS002G036082F03LogArgument = q11EdgeS002G036082F03LogValue := by
  refine q11LogI082_exact q11EdgeS002G036082F03LogArgument q11EdgeS002G036082F03LogK q11EdgeS002G036082F03LogPositive q11EdgeS002G036082F03LogValue q11EdgeS002G036082F03LogK_exact q11EdgeS002G036082F03LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G036082F03LogArgument = N3.frac (881150156594877673866035003124100495840065801) (25402955620278014310395841134808420025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25402955620278014310395841134808420025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25402955620278014310395841134808420024999999 rfl
  have hInt7 : (0 : Int) * 25402955620278014310395841134808420025000000 < (881150156594877673866035003124100495840065801 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 881150156594877673866035003124100495840065800 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G036082F03LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G036082F03LogPositive.lo = N3.frac (1949633413507) (549755813888) := rfl
  have hBridge10 : q11EdgeS002G036082F03LogPositive.hi = N3.frac (487408353377) (137438953472) := rfl
  have hBridge11 : q11EdgeS002G036082F03LogValue.lo = N3.frac (1949633413507) (549755813888) := rfl
  have hBridge12 : q11EdgeS002G036082F03LogValue.hi = N3.frac (487408353377) (137438953472) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1949633413507 : Int) * 549755813888 = (1949633413507 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS002G036082F03LogPositive.lo = q11EdgeS002G036082F03LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (487408353377 : Int) * 137438953472 = (487408353377 : Int) * 137438953472 := rfl
  have hBridge20 : q11EdgeS002G036082F03LogPositive.hi = q11EdgeS002G036082F03LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G036082F03AtanMagnitude : Rat := ((9888814165219003942783 : Rat) / 341946429650000000000)
def q11EdgeS002G036082F03AtanReduced : Rat := ((341946429650000000000 : Rat) / 9888814165219003942783)
def q11EdgeS002G036082F03AtanRatio : Rat := ((341946429650000000000 : Rat) / 9888814165219003942783)
def q11EdgeS002G036082F03AtanDown : Rat := ((38020137621 : Rat) / 1099511627776)
def q11EdgeS002G036082F03AtanUp : Rat := ((19010068811 : Rat) / 549755813888)
def q11EdgeS002G036082F03AtanIndex : Nat := 0
theorem q11EdgeS002G036082F03AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G036082F03AtanArgument = q11EdgeS002G036082F03AtanMagnitude := by
  have hBridge1 : q11EdgeS002G036082F03AtanArgument = N3.frac (9888814165219003942783) (341946429650000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (341946429650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 341946429649999999999 rfl
  have hInt5 : (0 : Int) * 341946429650000000000 ≤ (9888814165219003942783 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9888814165219003942783 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G036082F03AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G036082F03AtanMagnitude = N3.frac (9888814165219003942783) (341946429650000000000) := rfl
  have hInt8 : (341946429650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (341946429650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (9888814165219003942783 : Int) * 341946429650000000000 = (9888814165219003942783 : Int) * 341946429650000000000 := rfl
  have hBridge11 : q11EdgeS002G036082F03AtanArgument = q11EdgeS002G036082F03AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G036082F03AtanReduced_exact : q11AtanPArg082 q11EdgeS002G036082F03AtanMagnitude = q11EdgeS002G036082F03AtanReduced := by
  have hBridge1 : q11EdgeS002G036082F03AtanMagnitude = N3.frac (9888814165219003942783) (341946429650000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (341946429650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 341946429649999999999 rfl
  have hInt5 : (1 : Int) * 341946429650000000000 < (9888814165219003942783 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9546867735569003942782 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G036082F03AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (341946429650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (9888814165219003942783 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (9888814165219003942783 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 341946429650000000000 * (9888814165219003942783 : Int) = (341946429650000000000 : Int) * 1 * (9888814165219003942783 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G036082F03AtanMagnitude) = N3.frac (341946429650000000000) (9888814165219003942783) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G036082F03AtanReduced = N3.frac (341946429650000000000) (9888814165219003942783) := rfl
  have hInt14 : (9888814165219003942783 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9888814165219003942783 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (341946429650000000000 : Int) * 9888814165219003942783 = (341946429650000000000 : Int) * 9888814165219003942783 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G036082F03AtanMagnitude) = q11EdgeS002G036082F03AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G036082F03AtanIndex_exact : atIdx q11EdgeS002G036082F03AtanReduced = q11EdgeS002G036082F03AtanIndex := by
  have hBridge1 : q11EdgeS002G036082F03AtanReduced = N3.frac (341946429650000000000) (9888814165219003942783) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (9888814165219003942783 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9888814165219003942782 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (341946429650000000000 : Int) * 8 < (1 : Int) * 9888814165219003942783 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7153242728019003942782 rfl
  have hBridge13 : q11EdgeS002G036082F03AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS002G036082F03AtanIndex]
theorem q11EdgeS002G036082F03AtanRatio_exact : (q11EdgeS002G036082F03AtanReduced - (q11EdgeS002G036082F03AtanIndex : Rat) / 4) / (1 + q11EdgeS002G036082F03AtanReduced * ((q11EdgeS002G036082F03AtanIndex : Rat) / 4)) = q11EdgeS002G036082F03AtanRatio := by
  have hBridge1 : q11EdgeS002G036082F03AtanReduced = N3.frac (341946429650000000000) (9888814165219003942783) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS002G036082F03AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS002G036082F03AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS002G036082F03AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G036082F03AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (9888814165219003942783 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9888814165219003942783 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((341946429650000000000 : Int) * 1 - (0 : Int) * 9888814165219003942783) * (9888814165219003942783 : Int) = (341946429650000000000 : Int) * 9888814165219003942783 * 1 := rfl
  have hBridge16 : (q11EdgeS002G036082F03AtanReduced - ((q11EdgeS002G036082F03AtanIndex : Rat) / (4 : Rat))) = N3.frac (341946429650000000000) (9888814165219003942783) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (9888814165219003942783 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (341946429650000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 9888814165219003942783 * 1 := rfl
  have hBridge22 : (q11EdgeS002G036082F03AtanReduced * ((q11EdgeS002G036082F03AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G036082F03AtanReduced * ((q11EdgeS002G036082F03AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (9888814165219003942783 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (9888814165219003942783 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (341946429650000000000 : Int) * 1 * (9888814165219003942783 : Int) = (341946429650000000000 : Int) * 9888814165219003942783 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G036082F03AtanReduced - ((q11EdgeS002G036082F03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G036082F03AtanReduced * ((q11EdgeS002G036082F03AtanIndex : Rat) / (4 : Rat))))) = N3.frac (341946429650000000000) (9888814165219003942783) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G036082F03AtanRatio = N3.frac (341946429650000000000) (9888814165219003942783) := rfl
  have hInt35 : (9888814165219003942783 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (9888814165219003942783 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (341946429650000000000 : Int) * 9888814165219003942783 = (341946429650000000000 : Int) * 9888814165219003942783 := rfl
  have hBridge38 : ((q11EdgeS002G036082F03AtanReduced - ((q11EdgeS002G036082F03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G036082F03AtanReduced * ((q11EdgeS002G036082F03AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G036082F03AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G036082F03AtanDown_exact : rdn q11EdgeS002G036082F03AtanRatio = q11EdgeS002G036082F03AtanDown := by
  have hBridge1 : q11EdgeS002G036082F03AtanRatio = N3.frac (341946429650000000000) (9888814165219003942783) := rfl
  have hInt2 : 0 < (9888814165219003942783 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (38020137621 : Int) * 9888814165219003942783 ≤ (341946429650000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6542208449248730260757 rfl
  have hInt4 : (341946429650000000000 : Int) * 1099511627776 < ((38020137621 : Int)+1) * 9888814165219003942783 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3346605715970273682025 rfl
  have hBridge5 : (rdn q11EdgeS002G036082F03AtanRatio) = N3.frac (38020137621) 1099511627776 := root129_rdn_cert (38020137621 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G036082F03AtanDown = N3.frac (38020137621) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (38020137621 : Int) * 1099511627776 = (38020137621 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G036082F03AtanRatio) = q11EdgeS002G036082F03AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G036082F03AtanUp_exact : rup q11EdgeS002G036082F03AtanRatio = q11EdgeS002G036082F03AtanUp := by
  have hBridge1 : q11EdgeS002G036082F03AtanRatio = N3.frac (341946429650000000000) (9888814165219003942783) := rfl
  have hInt2 : 0 < (9888814165219003942783 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((38020137622 : Int)-1) * 9888814165219003942783 < (341946429650000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6542208449248730260756 rfl
  have hInt4 : (341946429650000000000 : Int) * 1099511627776 ≤ (38020137622 : Int) * 9888814165219003942783 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3346605715970273682026 rfl
  have hBridge5 : (rup q11EdgeS002G036082F03AtanRatio) = N3.frac (38020137622) 1099511627776 := root129_rup_cert (38020137622 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G036082F03AtanUp = N3.frac (19010068811) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (38020137622 : Int) * 549755813888 = (19010068811 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G036082F03AtanRatio) = q11EdgeS002G036082F03AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G036082F03AtanH0 : Rat := ((993770240583981335780315588575077014220333813601971302666918968962696389169465686125821853275667144712763045219409599408277 : Rat) / (385 * 2 ^ 400))
def q11EdgeS002G036082F03AtanH1 : Rat := ((821765530869995797016362003635247365764697497616334126153075514127754527972041193283060986332140489 : Rat) / (1155 * 2 ^ 320))
def q11EdgeS002G036082F03AtanH2 : Rat := ((135931136429212290946897434063630387749611179935901595369988743731406205477 : Rat) / (385 * 2 ^ 240))
def q11EdgeS002G036082F03AtanH3 : Rat := ((16061581465547793720519473909225957748390112695255 : Rat) / (77 * 2 ^ 160))
def q11EdgeS002G036082F03AtanH4 : Rat := ((13285174237978442905911167 : Rat) / (99 * 2 ^ 80))
def q11EdgeS002G036082F03AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G036082F03AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G036082F03AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G036082F03AtanP1 : Rat := ((1445530864719779539641 : Rat) / (1 * 2 ^ 80))
def q11EdgeS002G036082F03AtanP2 : Rat := ((2089559480857513576171636545333809890408881 : Rat) / (1 * 2 ^ 160))
def q11EdgeS002G036082F03AtanP3 : Rat := ((3020522723247375221839223661443085519096436374794301027437951721 : Rat) / (1 * 2 ^ 240))
def q11EdgeS002G036082F03AtanP4 : Rat := ((4366258824041521645371620034152093553595698708835260274601558987247079143433363672161 : Rat) / (1 * 2 ^ 320))
def q11EdgeS002G036082F03AtanP5 : Rat := ((6311561893507108522230799982022306828486387257049793995292850558343360668225218931227462189212177827634201 : Rat) / (1 * 2 ^ 400))
def q11EdgeS002G036082F03AtanP6 : Rat := ((9123557521653739686406276344516202682466194269122561369752235654370734651266212021630364217724551668109585040725236643926861841 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS002G036082F03AtanH6_exact : hsum (-q11EdgeS002G036082F03AtanDown ^ 2) 6 0 = q11EdgeS002G036082F03AtanH6 := by
  have hBridge1 : q11EdgeS002G036082F03AtanDown = N3.frac (38020137621) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (38020137621 : Int) * (38020137621 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1445530864719779539641 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G036082F03AtanDown * q11EdgeS002G036082F03AtanDown) = N3.frac (1445530864719779539641) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G036082F03AtanDown ^ 2) = (q11EdgeS002G036082F03AtanDown * q11EdgeS002G036082F03AtanDown) := pow_two q11EdgeS002G036082F03AtanDown
  have hBridge8 : (q11EdgeS002G036082F03AtanDown ^ 2) = N3.frac (1445530864719779539641) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G036082F03AtanDown ^ 2)) = N3.frac (-1445530864719779539641) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1445530864719779539641) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G036082F03AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G036082F03AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G036082F03AtanH5_exact : hsum (-q11EdgeS002G036082F03AtanDown ^ 2) 5 1 = q11EdgeS002G036082F03AtanH5 := by
  have hBridge1 : q11EdgeS002G036082F03AtanDown = N3.frac (38020137621) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (38020137621 : Int) * (38020137621 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1445530864719779539641 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G036082F03AtanDown * q11EdgeS002G036082F03AtanDown) = N3.frac (1445530864719779539641) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G036082F03AtanDown ^ 2) = (q11EdgeS002G036082F03AtanDown * q11EdgeS002G036082F03AtanDown) := pow_two q11EdgeS002G036082F03AtanDown
  have hBridge8 : (q11EdgeS002G036082F03AtanDown ^ 2) = N3.frac (1445530864719779539641) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G036082F03AtanDown ^ 2)) = N3.frac (-1445530864719779539641) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1445530864719779539641) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G036082F03AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G036082F03AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-1445530864719779539641 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G036082F03AtanDown ^ 2)) * q11EdgeS002G036082F03AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G036082F03AtanDown ^ 2)) * q11EdgeS002G036082F03AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G036082F03AtanDown ^ 2)) * q11EdgeS002G036082F03AtanH6)) = q11EdgeS002G036082F03AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G036082F03AtanDown ^ 2) 5 0 q11EdgeS002G036082F03AtanH6 q11EdgeS002G036082F03AtanH5 q11EdgeS002G036082F03AtanH6_exact hBridge33
private theorem root158SharedFracBridge_8c5d0366846667c1 : q11EdgeS002G036082F03AtanH4 = N3.frac (13285174237978442905911167) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS002G036082F03AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G036082F03AtanH4_exact : hsum (-q11EdgeS002G036082F03AtanDown ^ 2) 4 2 = q11EdgeS002G036082F03AtanH4 := by
  have hBridge1 : q11EdgeS002G036082F03AtanDown = N3.frac (38020137621) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (38020137621 : Int) * (38020137621 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1445530864719779539641 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G036082F03AtanDown * q11EdgeS002G036082F03AtanDown) = N3.frac (1445530864719779539641) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G036082F03AtanDown ^ 2) = (q11EdgeS002G036082F03AtanDown * q11EdgeS002G036082F03AtanDown) := pow_two q11EdgeS002G036082F03AtanDown
  have hBridge8 : (q11EdgeS002G036082F03AtanDown ^ 2) = N3.frac (1445530864719779539641) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G036082F03AtanDown ^ 2)) = N3.frac (-1445530864719779539641) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1445530864719779539641) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G036082F03AtanH4 = N3.frac (13285174237978442905911167) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_8c5d0366846667c1
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G036082F03AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-1445530864719779539641 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-1445530864719779539641 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G036082F03AtanDown ^ 2)) * q11EdgeS002G036082F03AtanH5) = N3.frac (-1445530864719779539641) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-1445530864719779539641 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13285174237978442905911167 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G036082F03AtanDown ^ 2)) * q11EdgeS002G036082F03AtanH5)) = N3.frac (13285174237978442905911167) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13285174237978442905911167 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13285174237978442905911167 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G036082F03AtanDown ^ 2)) * q11EdgeS002G036082F03AtanH5)) = q11EdgeS002G036082F03AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G036082F03AtanDown ^ 2) 4 1 q11EdgeS002G036082F03AtanH5 q11EdgeS002G036082F03AtanH4 q11EdgeS002G036082F03AtanH5_exact hBridge33
private theorem root158SharedFracBridge_9746168d238db9e3 : q11EdgeS002G036082F03AtanH3 = N3.frac (16061581465547793720519473909225957748390112695255) (((77 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS002G036082F03AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G036082F03AtanH3_exact : hsum (-q11EdgeS002G036082F03AtanDown ^ 2) 3 3 = q11EdgeS002G036082F03AtanH3 := by
  have hBridge1 : q11EdgeS002G036082F03AtanDown = N3.frac (38020137621) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (38020137621 : Int) * (38020137621 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1445530864719779539641 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G036082F03AtanDown * q11EdgeS002G036082F03AtanDown) = N3.frac (1445530864719779539641) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G036082F03AtanDown ^ 2) = (q11EdgeS002G036082F03AtanDown * q11EdgeS002G036082F03AtanDown) := pow_two q11EdgeS002G036082F03AtanDown
  have hBridge8 : (q11EdgeS002G036082F03AtanDown ^ 2) = N3.frac (1445530864719779539641) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G036082F03AtanDown ^ 2)) = N3.frac (-1445530864719779539641) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1445530864719779539641) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G036082F03AtanH3 = N3.frac (16061581465547793720519473909225957748390112695255) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_9746168d238db9e3
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G036082F03AtanH4 = N3.frac (13285174237978442905911167) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_8c5d0366846667c1
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-1445530864719779539641 : Int) * (13285174237978442905911167 : Int) * (((11 * 2 ^ 160 : Nat) : Int) : Int) = (-2133792156019768531579892950450781117877896783 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G036082F03AtanDown ^ 2)) * q11EdgeS002G036082F03AtanH4) = N3.frac (-2133792156019768531579892950450781117877896783) (((11 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 160 : Nat) : Int) + (-2133792156019768531579892950450781117877896783 : Int) * 7) * (((77 * 2 ^ 160 : Nat) : Int) : Int) = (16061581465547793720519473909225957748390112695255 : Int) * 7 * ((11 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G036082F03AtanDown ^ 2)) * q11EdgeS002G036082F03AtanH4)) = N3.frac (16061581465547793720519473909225957748390112695255) (((77 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (16061581465547793720519473909225957748390112695255 : Int) * ((77 * 2 ^ 160 : Nat) : Int) = (16061581465547793720519473909225957748390112695255 : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G036082F03AtanDown ^ 2)) * q11EdgeS002G036082F03AtanH4)) = q11EdgeS002G036082F03AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G036082F03AtanDown ^ 2) 3 2 q11EdgeS002G036082F03AtanH4 q11EdgeS002G036082F03AtanH3 q11EdgeS002G036082F03AtanH4_exact hBridge33
private theorem root158SharedFracBridge_2fe0e0f965dfa861 : q11EdgeS002G036082F03AtanH2 = N3.frac (135931136429212290946897434063630387749611179935901595369988743731406205477) (((385 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS002G036082F03AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G036082F03AtanH2_exact : hsum (-q11EdgeS002G036082F03AtanDown ^ 2) 2 4 = q11EdgeS002G036082F03AtanH2 := by
  have hBridge1 : q11EdgeS002G036082F03AtanDown = N3.frac (38020137621) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (38020137621 : Int) * (38020137621 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1445530864719779539641 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G036082F03AtanDown * q11EdgeS002G036082F03AtanDown) = N3.frac (1445530864719779539641) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G036082F03AtanDown ^ 2) = (q11EdgeS002G036082F03AtanDown * q11EdgeS002G036082F03AtanDown) := pow_two q11EdgeS002G036082F03AtanDown
  have hBridge8 : (q11EdgeS002G036082F03AtanDown ^ 2) = N3.frac (1445530864719779539641) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G036082F03AtanDown ^ 2)) = N3.frac (-1445530864719779539641) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1445530864719779539641) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G036082F03AtanH2 = N3.frac (135931136429212290946897434063630387749611179935901595369988743731406205477) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_2fe0e0f965dfa861
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G036082F03AtanH3 = N3.frac (16061581465547793720519473909225957748390112695255) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_9746168d238db9e3
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-1445530864719779539641 : Int) * (16061581465547793720519473909225957748390112695255 : Int) * (((77 * 2 ^ 240 : Nat) : Int) : Int) = (-23217511744660486203294698714867593821016024704212881074986753625103455 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G036082F03AtanDown ^ 2)) * q11EdgeS002G036082F03AtanH3) = N3.frac (-23217511744660486203294698714867593821016024704212881074986753625103455) (((77 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 240 : Nat) : Int) + (-23217511744660486203294698714867593821016024704212881074986753625103455 : Int) * 5) * (((385 * 2 ^ 240 : Nat) : Int) : Int) = (135931136429212290946897434063630387749611179935901595369988743731406205477 : Int) * 5 * ((77 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G036082F03AtanDown ^ 2)) * q11EdgeS002G036082F03AtanH3)) = N3.frac (135931136429212290946897434063630387749611179935901595369988743731406205477) (((385 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (135931136429212290946897434063630387749611179935901595369988743731406205477 : Int) * ((385 * 2 ^ 240 : Nat) : Int) = (135931136429212290946897434063630387749611179935901595369988743731406205477 : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G036082F03AtanDown ^ 2)) * q11EdgeS002G036082F03AtanH3)) = q11EdgeS002G036082F03AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G036082F03AtanDown ^ 2) 2 3 q11EdgeS002G036082F03AtanH3 q11EdgeS002G036082F03AtanH2 q11EdgeS002G036082F03AtanH3_exact hBridge33
private theorem root158SharedFracBridge_20b33428ee32edce : q11EdgeS002G036082F03AtanH1 = N3.frac (821765530869995797016362003635247365764697497616334126153075514127754527972041193283060986332140489) (((1155 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS002G036082F03AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G036082F03AtanH1_exact : hsum (-q11EdgeS002G036082F03AtanDown ^ 2) 1 5 = q11EdgeS002G036082F03AtanH1 := by
  have hBridge1 : q11EdgeS002G036082F03AtanDown = N3.frac (38020137621) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (38020137621 : Int) * (38020137621 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1445530864719779539641 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G036082F03AtanDown * q11EdgeS002G036082F03AtanDown) = N3.frac (1445530864719779539641) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G036082F03AtanDown ^ 2) = (q11EdgeS002G036082F03AtanDown * q11EdgeS002G036082F03AtanDown) := pow_two q11EdgeS002G036082F03AtanDown
  have hBridge8 : (q11EdgeS002G036082F03AtanDown ^ 2) = N3.frac (1445530864719779539641) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G036082F03AtanDown ^ 2)) = N3.frac (-1445530864719779539641) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1445530864719779539641) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G036082F03AtanH1 = N3.frac (821765530869995797016362003635247365764697497616334126153075514127754527972041193283060986332140489) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_20b33428ee32edce
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G036082F03AtanH2 = N3.frac (135931136429212290946897434063630387749611179935901595369988743731406205477) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_2fe0e0f965dfa861
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-1445530864719779539641 : Int) * (135931136429212290946897434063630387749611179935901595369988743731406205477 : Int) * (((385 * 2 ^ 320 : Nat) : Int) : Int) = (-196492653184861568573784413343399452447914496992396758845168294600022151168472825259805712813757 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G036082F03AtanDown ^ 2)) * q11EdgeS002G036082F03AtanH2) = N3.frac (-196492653184861568573784413343399452447914496992396758845168294600022151168472825259805712813757) (((385 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 320 : Nat) : Int) + (-196492653184861568573784413343399452447914496992396758845168294600022151168472825259805712813757 : Int) * 3) * (((1155 * 2 ^ 320 : Nat) : Int) : Int) = (821765530869995797016362003635247365764697497616334126153075514127754527972041193283060986332140489 : Int) * 3 * ((385 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G036082F03AtanDown ^ 2)) * q11EdgeS002G036082F03AtanH2)) = N3.frac (821765530869995797016362003635247365764697497616334126153075514127754527972041193283060986332140489) (((1155 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (821765530869995797016362003635247365764697497616334126153075514127754527972041193283060986332140489 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) = (821765530869995797016362003635247365764697497616334126153075514127754527972041193283060986332140489 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G036082F03AtanDown ^ 2)) * q11EdgeS002G036082F03AtanH2)) = q11EdgeS002G036082F03AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G036082F03AtanDown ^ 2) 1 4 q11EdgeS002G036082F03AtanH2 q11EdgeS002G036082F03AtanH1 q11EdgeS002G036082F03AtanH2_exact hBridge33
private theorem root158SharedFracBridge_d08696a47a8ba161 : q11EdgeS002G036082F03AtanH0 = N3.frac (993770240583981335780315588575077014220333813601971302666918968962696389169465686125821853275667144712763045219409599408277) (((385 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS002G036082F03AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G036082F03AtanH0_exact : hsum (-q11EdgeS002G036082F03AtanDown ^ 2) 0 6 = q11EdgeS002G036082F03AtanH0 := by
  have hBridge1 : q11EdgeS002G036082F03AtanDown = N3.frac (38020137621) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (38020137621 : Int) * (38020137621 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1445530864719779539641 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G036082F03AtanDown * q11EdgeS002G036082F03AtanDown) = N3.frac (1445530864719779539641) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G036082F03AtanDown ^ 2) = (q11EdgeS002G036082F03AtanDown * q11EdgeS002G036082F03AtanDown) := pow_two q11EdgeS002G036082F03AtanDown
  have hBridge8 : (q11EdgeS002G036082F03AtanDown ^ 2) = N3.frac (1445530864719779539641) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G036082F03AtanDown ^ 2)) = N3.frac (-1445530864719779539641) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1445530864719779539641) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G036082F03AtanH0 = N3.frac (993770240583981335780315588575077014220333813601971302666918968962696389169465686125821853275667144712763045219409599408277) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_d08696a47a8ba161
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G036082F03AtanH1 = N3.frac (821765530869995797016362003635247365764697497616334126153075514127754527972041193283060986332140489) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_20b33428ee32edce
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-1445530864719779539641 : Int) * (821765530869995797016362003635247365764697497616334126153075514127754527972041193283060986332140489 : Int) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (-395962479478471237213292646082557396602916637279749772884883305452945307018173806591607737185920390059675990098185541483 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G036082F03AtanDown ^ 2)) * q11EdgeS002G036082F03AtanH1) = N3.frac (-395962479478471237213292646082557396602916637279749772884883305452945307018173806591607737185920390059675990098185541483) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 400 : Nat) : Int) + (-395962479478471237213292646082557396602916637279749772884883305452945307018173806591607737185920390059675990098185541483 : Int) * 1) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (993770240583981335780315588575077014220333813601971302666918968962696389169465686125821853275667144712763045219409599408277 : Int) * 1 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G036082F03AtanDown ^ 2)) * q11EdgeS002G036082F03AtanH1)) = N3.frac (993770240583981335780315588575077014220333813601971302666918968962696389169465686125821853275667144712763045219409599408277) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (993770240583981335780315588575077014220333813601971302666918968962696389169465686125821853275667144712763045219409599408277 : Int) * ((385 * 2 ^ 400 : Nat) : Int) = (993770240583981335780315588575077014220333813601971302666918968962696389169465686125821853275667144712763045219409599408277 : Int) * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G036082F03AtanDown ^ 2)) * q11EdgeS002G036082F03AtanH1)) = q11EdgeS002G036082F03AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G036082F03AtanDown ^ 2) 0 5 q11EdgeS002G036082F03AtanH1 q11EdgeS002G036082F03AtanH0 q11EdgeS002G036082F03AtanH1_exact hBridge33
theorem q11EdgeS002G036082F03AtanP0_exact : (q11EdgeS002G036082F03AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G036082F03AtanP0 := by
  have hBridge1 : q11EdgeS002G036082F03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G036082F03AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_cdf25f9163b90018 : q11EdgeS002G036082F03AtanP1 = N3.frac (1445530864719779539641) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS002G036082F03AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G036082F03AtanP1_exact : (q11EdgeS002G036082F03AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G036082F03AtanP1 := by
  have hBridge1 : q11EdgeS002G036082F03AtanP1 = N3.frac (1445530864719779539641) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_cdf25f9163b90018
  have hBridge2 : q11EdgeS002G036082F03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G036082F03AtanDown = N3.frac (38020137621) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (38020137621 : Int) * (38020137621 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1445530864719779539641 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G036082F03AtanDown * q11EdgeS002G036082F03AtanDown) = N3.frac (1445530864719779539641) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G036082F03AtanDown ^ 2) = (q11EdgeS002G036082F03AtanDown * q11EdgeS002G036082F03AtanDown) := pow_two q11EdgeS002G036082F03AtanDown
  have hBridge10 : (q11EdgeS002G036082F03AtanDown ^ 2) = N3.frac (1445530864719779539641) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (1445530864719779539641 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1445530864719779539641 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G036082F03AtanP0 * (q11EdgeS002G036082F03AtanDown ^ 2)) = N3.frac (1445530864719779539641) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1445530864719779539641 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (1445530864719779539641 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G036082F03AtanP0 * (q11EdgeS002G036082F03AtanDown ^ 2)) = q11EdgeS002G036082F03AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G036082F03AtanDown ^ 2) 0 q11EdgeS002G036082F03AtanP0 q11EdgeS002G036082F03AtanP1 q11EdgeS002G036082F03AtanP0_exact hBridge19
private theorem root158SharedFracBridge_de907caa64f28def : q11EdgeS002G036082F03AtanP2 = N3.frac (2089559480857513576171636545333809890408881) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS002G036082F03AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G036082F03AtanP2_exact : (q11EdgeS002G036082F03AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G036082F03AtanP2 := by
  have hBridge1 : q11EdgeS002G036082F03AtanP2 = N3.frac (2089559480857513576171636545333809890408881) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_de907caa64f28def
  have hBridge2 : q11EdgeS002G036082F03AtanP1 = N3.frac (1445530864719779539641) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_cdf25f9163b90018
  have hBridge3 : q11EdgeS002G036082F03AtanDown = N3.frac (38020137621) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (38020137621 : Int) * (38020137621 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1445530864719779539641 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G036082F03AtanDown * q11EdgeS002G036082F03AtanDown) = N3.frac (1445530864719779539641) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G036082F03AtanDown ^ 2) = (q11EdgeS002G036082F03AtanDown * q11EdgeS002G036082F03AtanDown) := pow_two q11EdgeS002G036082F03AtanDown
  have hBridge10 : (q11EdgeS002G036082F03AtanDown ^ 2) = N3.frac (1445530864719779539641) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1445530864719779539641 : Int) * (1445530864719779539641 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (2089559480857513576171636545333809890408881 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G036082F03AtanP1 * (q11EdgeS002G036082F03AtanDown ^ 2)) = N3.frac (2089559480857513576171636545333809890408881) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2089559480857513576171636545333809890408881 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (2089559480857513576171636545333809890408881 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G036082F03AtanP1 * (q11EdgeS002G036082F03AtanDown ^ 2)) = q11EdgeS002G036082F03AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G036082F03AtanDown ^ 2) 1 q11EdgeS002G036082F03AtanP1 q11EdgeS002G036082F03AtanP2 q11EdgeS002G036082F03AtanP1_exact hBridge19
private theorem root158SharedFracBridge_042b6c4b6d1571a5 : q11EdgeS002G036082F03AtanP3 = N3.frac (3020522723247375221839223661443085519096436374794301027437951721) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS002G036082F03AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G036082F03AtanP3_exact : (q11EdgeS002G036082F03AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G036082F03AtanP3 := by
  have hBridge1 : q11EdgeS002G036082F03AtanP3 = N3.frac (3020522723247375221839223661443085519096436374794301027437951721) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_042b6c4b6d1571a5
  have hBridge2 : q11EdgeS002G036082F03AtanP2 = N3.frac (2089559480857513576171636545333809890408881) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_de907caa64f28def
  have hBridge3 : q11EdgeS002G036082F03AtanDown = N3.frac (38020137621) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (38020137621 : Int) * (38020137621 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1445530864719779539641 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G036082F03AtanDown * q11EdgeS002G036082F03AtanDown) = N3.frac (1445530864719779539641) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G036082F03AtanDown ^ 2) = (q11EdgeS002G036082F03AtanDown * q11EdgeS002G036082F03AtanDown) := pow_two q11EdgeS002G036082F03AtanDown
  have hBridge10 : (q11EdgeS002G036082F03AtanDown ^ 2) = N3.frac (1445530864719779539641) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2089559480857513576171636545333809890408881 : Int) * (1445530864719779539641 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (3020522723247375221839223661443085519096436374794301027437951721 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G036082F03AtanP2 * (q11EdgeS002G036082F03AtanDown ^ 2)) = N3.frac (3020522723247375221839223661443085519096436374794301027437951721) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3020522723247375221839223661443085519096436374794301027437951721 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (3020522723247375221839223661443085519096436374794301027437951721 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G036082F03AtanP2 * (q11EdgeS002G036082F03AtanDown ^ 2)) = q11EdgeS002G036082F03AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G036082F03AtanDown ^ 2) 2 q11EdgeS002G036082F03AtanP2 q11EdgeS002G036082F03AtanP3 q11EdgeS002G036082F03AtanP2_exact hBridge19
private theorem root158SharedFracBridge_0c444dc6f34ae5e0 : q11EdgeS002G036082F03AtanP4 = N3.frac (4366258824041521645371620034152093553595698708835260274601558987247079143433363672161) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS002G036082F03AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G036082F03AtanP4_exact : (q11EdgeS002G036082F03AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G036082F03AtanP4 := by
  have hBridge1 : q11EdgeS002G036082F03AtanP4 = N3.frac (4366258824041521645371620034152093553595698708835260274601558987247079143433363672161) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_0c444dc6f34ae5e0
  have hBridge2 : q11EdgeS002G036082F03AtanP3 = N3.frac (3020522723247375221839223661443085519096436374794301027437951721) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_042b6c4b6d1571a5
  have hBridge3 : q11EdgeS002G036082F03AtanDown = N3.frac (38020137621) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (38020137621 : Int) * (38020137621 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1445530864719779539641 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G036082F03AtanDown * q11EdgeS002G036082F03AtanDown) = N3.frac (1445530864719779539641) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G036082F03AtanDown ^ 2) = (q11EdgeS002G036082F03AtanDown * q11EdgeS002G036082F03AtanDown) := pow_two q11EdgeS002G036082F03AtanDown
  have hBridge10 : (q11EdgeS002G036082F03AtanDown ^ 2) = N3.frac (1445530864719779539641) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3020522723247375221839223661443085519096436374794301027437951721 : Int) * (1445530864719779539641 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (4366258824041521645371620034152093553595698708835260274601558987247079143433363672161 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G036082F03AtanP3 * (q11EdgeS002G036082F03AtanDown ^ 2)) = N3.frac (4366258824041521645371620034152093553595698708835260274601558987247079143433363672161) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4366258824041521645371620034152093553595698708835260274601558987247079143433363672161 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (4366258824041521645371620034152093553595698708835260274601558987247079143433363672161 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G036082F03AtanP3 * (q11EdgeS002G036082F03AtanDown ^ 2)) = q11EdgeS002G036082F03AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G036082F03AtanDown ^ 2) 3 q11EdgeS002G036082F03AtanP3 q11EdgeS002G036082F03AtanP4 q11EdgeS002G036082F03AtanP3_exact hBridge19
private theorem root158SharedFracBridge_917dd2dae42d1370 : q11EdgeS002G036082F03AtanP5 = N3.frac (6311561893507108522230799982022306828486387257049793995292850558343360668225218931227462189212177827634201) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS002G036082F03AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G036082F03AtanP5_exact : (q11EdgeS002G036082F03AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G036082F03AtanP5 := by
  have hBridge1 : q11EdgeS002G036082F03AtanP5 = N3.frac (6311561893507108522230799982022306828486387257049793995292850558343360668225218931227462189212177827634201) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_917dd2dae42d1370
  have hBridge2 : q11EdgeS002G036082F03AtanP4 = N3.frac (4366258824041521645371620034152093553595698708835260274601558987247079143433363672161) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_0c444dc6f34ae5e0
  have hBridge3 : q11EdgeS002G036082F03AtanDown = N3.frac (38020137621) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (38020137621 : Int) * (38020137621 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1445530864719779539641 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G036082F03AtanDown * q11EdgeS002G036082F03AtanDown) = N3.frac (1445530864719779539641) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G036082F03AtanDown ^ 2) = (q11EdgeS002G036082F03AtanDown * q11EdgeS002G036082F03AtanDown) := pow_two q11EdgeS002G036082F03AtanDown
  have hBridge10 : (q11EdgeS002G036082F03AtanDown ^ 2) = N3.frac (1445530864719779539641) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4366258824041521645371620034152093553595698708835260274601558987247079143433363672161 : Int) * (1445530864719779539641 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (6311561893507108522230799982022306828486387257049793995292850558343360668225218931227462189212177827634201 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G036082F03AtanP4 * (q11EdgeS002G036082F03AtanDown ^ 2)) = N3.frac (6311561893507108522230799982022306828486387257049793995292850558343360668225218931227462189212177827634201) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (6311561893507108522230799982022306828486387257049793995292850558343360668225218931227462189212177827634201 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (6311561893507108522230799982022306828486387257049793995292850558343360668225218931227462189212177827634201 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G036082F03AtanP4 * (q11EdgeS002G036082F03AtanDown ^ 2)) = q11EdgeS002G036082F03AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G036082F03AtanDown ^ 2) 4 q11EdgeS002G036082F03AtanP4 q11EdgeS002G036082F03AtanP5 q11EdgeS002G036082F03AtanP4_exact hBridge19
private theorem root158SharedFracBridge_462dae58bebb61b5 : q11EdgeS002G036082F03AtanP6 = N3.frac (9123557521653739686406276344516202682466194269122561369752235654370734651266212021630364217724551668109585040725236643926861841) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS002G036082F03AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G036082F03AtanP6_exact : (q11EdgeS002G036082F03AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G036082F03AtanP6 := by
  have hBridge1 : q11EdgeS002G036082F03AtanP6 = N3.frac (9123557521653739686406276344516202682466194269122561369752235654370734651266212021630364217724551668109585040725236643926861841) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_462dae58bebb61b5
  have hBridge2 : q11EdgeS002G036082F03AtanP5 = N3.frac (6311561893507108522230799982022306828486387257049793995292850558343360668225218931227462189212177827634201) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_917dd2dae42d1370
  have hBridge3 : q11EdgeS002G036082F03AtanDown = N3.frac (38020137621) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (38020137621 : Int) * (38020137621 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1445530864719779539641 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G036082F03AtanDown * q11EdgeS002G036082F03AtanDown) = N3.frac (1445530864719779539641) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G036082F03AtanDown ^ 2) = (q11EdgeS002G036082F03AtanDown * q11EdgeS002G036082F03AtanDown) := pow_two q11EdgeS002G036082F03AtanDown
  have hBridge10 : (q11EdgeS002G036082F03AtanDown ^ 2) = N3.frac (1445530864719779539641) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (6311561893507108522230799982022306828486387257049793995292850558343360668225218931227462189212177827634201 : Int) * (1445530864719779539641 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (9123557521653739686406276344516202682466194269122561369752235654370734651266212021630364217724551668109585040725236643926861841 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G036082F03AtanP5 * (q11EdgeS002G036082F03AtanDown ^ 2)) = N3.frac (9123557521653739686406276344516202682466194269122561369752235654370734651266212021630364217724551668109585040725236643926861841) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (9123557521653739686406276344516202682466194269122561369752235654370734651266212021630364217724551668109585040725236643926861841 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (9123557521653739686406276344516202682466194269122561369752235654370734651266212021630364217724551668109585040725236643926861841 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G036082F03AtanP5 * (q11EdgeS002G036082F03AtanDown ^ 2)) = q11EdgeS002G036082F03AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G036082F03AtanDown ^ 2) 5 q11EdgeS002G036082F03AtanP5 q11EdgeS002G036082F03AtanP6 q11EdgeS002G036082F03AtanP5_exact hBridge19
def q11EdgeS002G036082F03AtanSeries : QI := ⟨((593803396240813409760802849537838860900392527053754113824352362758650317609283142679920375682623906981426391091180295510604406155197679577971480121598832096411 : Rat) / (5005 * 2 ^ 520)), ((593803396256437761522231153332020105233093851757256230210194977108664594721586793246444010240257452713967497196521154957746732224123214570662743000731348028261 : Rat) / (5005 * 2 ^ 520))⟩
def q11EdgeS002G036082F03AtanShifted : QI := ⟨((593803396240813409760802849537838860900392527053754113824352362758650317609283142679920375682623906981426391091180295510604406155197679577971480121598832096411 : Rat) / (5005 * 2 ^ 520)), ((593803396256437761522231153332020105233093851757256230210194977108664594721586793246444010240257452713967497196521154957746732224123214570662743000731348028261 : Rat) / (5005 * 2 ^ 520))⟩
def q11EdgeS002G036082F03AtanPositive : QI := ⟨((503371276339030796548490047750129063026925245406255790184329642435185497491983829205066299035795537567772820621504376027050621262194170391506677756957794410806527523317437423 : Rat) / (95462799072265625 * 2 ^ 520)), ((503371276339328807409835798263521807060574925705099327496206443421343055667020295319102529955440784399375387027928274906412646449976676175138589068183284417015993170614201361 : Rat) / (95462799072265625 * 2 ^ 520))⟩
def q11EdgeS002G036082F03AtanValue : QI := ⟨((1689103831445 : Rat) / 1099511627776), ((1689103831447 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_8f8d91159ac42718 : q11EdgeS002G036082F03AtanSeries.lo = N3.frac (593803396240813409760802849537838860900392527053754113824352362758650317609283142679920375682623906981426391091180295510604406155197679577971480121598832096411) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G036082F03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_e9d861391eae010e : q11EdgeS002G036082F03AtanSeries.hi = N3.frac (593803396256437761522231153332020105233093851757256230210194977108664594721586793246444010240257452713967497196521154957746732224123214570662743000731348028261) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G036082F03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G036082F03AtanSeries_exact : atser q11EdgeS002G036082F03AtanRatio = q11EdgeS002G036082F03AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G036082F03AtanRatio q11EdgeS002G036082F03AtanDown q11EdgeS002G036082F03AtanUp q11EdgeS002G036082F03AtanH0 q11EdgeS002G036082F03AtanP6 q11EdgeS002G036082F03AtanSeries
    q11EdgeS002G036082F03AtanDown_exact q11EdgeS002G036082F03AtanUp_exact q11EdgeS002G036082F03AtanH0_exact q11EdgeS002G036082F03AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G036082F03AtanDown = N3.frac (38020137621) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G036082F03AtanUp = N3.frac (19010068811) (549755813888) := rfl
  have hBridge6 : q11EdgeS002G036082F03AtanH0 = N3.frac (993770240583981335780315588575077014220333813601971302666918968962696389169465686125821853275667144712763045219409599408277) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_d08696a47a8ba161
  have hBridge7 : q11EdgeS002G036082F03AtanP6 = N3.frac (9123557521653739686406276344516202682466194269122561369752235654370734651266212021630364217724551668109585040725236643926861841) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_462dae58bebb61b5
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (38020137621 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 38020137621 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS002G036082F03AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (38020137621 : Int) * (993770240583981335780315588575077014220333813601971302666918968962696389169465686125821853275667144712763045219409599408277 : Int) * (((385 * 2 ^ 440 : Nat) : Int) : Int) = (37783281310657249794463010100436043371330865609706710644288903524017144331462859277540937183270134492567373494404999109871171706489017 : Int) * 1099511627776 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G036082F03AtanDown * q11EdgeS002G036082F03AtanH0) = N3.frac (37783281310657249794463010100436043371330865609706710644288903524017144331462859277540937183270134492567373494404999109871171706489017) (((385 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (38020137621 : Int) * (9123557521653739686406276344516202682466194269122561369752235654370734651266212021630364217724551668109585040725236643926861841 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (346878912566384870386476009536662834651694069792161294193998266251598321596014822969751076350241461892051540157576386849891461053473420261 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS002G036082F03AtanDown * q11EdgeS002G036082F03AtanP6) = N3.frac (346878912566384870386476009536662834651694069792161294193998266251598321596014822969751076350241461892051540157576386849891461053473420261) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (346878912566384870386476009536662834651694069792161294193998266251598321596014822969751076350241461892051540157576386849891461053473420261 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (346878912566384870386476009536662834651694069792161294193998266251598321596014822969751076350241461892051540157576386849891461053473420261 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS002G036082F03AtanDown * q11EdgeS002G036082F03AtanP6) / (13 : Rat)) = N3.frac (346878912566384870386476009536662834651694069792161294193998266251598321596014822969751076350241461892051540157576386849891461053473420261) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : ((37783281310657249794463010100436043371330865609706710644288903524017144331462859277540937183270134492567373494404999109871171706489017 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (346878912566384870386476009536662834651694069792161294193998266251598321596014822969751076350241461892051540157576386849891461053473420261 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (593803396240813409760802849537838860900392527053754113824352362758650317609283142679920375682623906981426391091180295510604406155197679577971480121598832096411 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS002G036082F03AtanDown * q11EdgeS002G036082F03AtanH0) - ((q11EdgeS002G036082F03AtanDown * q11EdgeS002G036082F03AtanP6) / (13 : Rat))) = N3.frac (593803396240813409760802849537838860900392527053754113824352362758650317609283142679920375682623906981426391091180295510604406155197679577971480121598832096411) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt37 : ((37783281310657249794463010100436043371330865609706710644288903524017144331462859277540937183270134492567373494404999109871171706489017 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (346878912566384870386476009536662834651694069792161294193998266251598321596014822969751076350241461892051540157576386849891461053473420261 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (593803396240813410027899612213955211097979054396984496506156796498614514138661807693651083311555320668134719880866221167484092076531497452387905132773365697381 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS002G036082F03AtanDown * q11EdgeS002G036082F03AtanH0) + ((q11EdgeS002G036082F03AtanDown * q11EdgeS002G036082F03AtanP6) / (13 : Rat))) = N3.frac (593803396240813410027899612213955211097979054396984496506156796498614514138661807693651083311555320668134719880866221167484092076531497452387905132773365697381) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((19010068811 : Int) * 1099511627776 - (38020137621 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS002G036082F03AtanUp - q11EdgeS002G036082F03AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt47 : ((593803396240813410027899612213955211097979054396984496506156796498614514138661807693651083311555320668134719880866221167484092076531497452387905132773365697381 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 520 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (593803396256437761522231153332020105233093851757256230210194977108664594721586793246444010240257452713967497196521154957746732224123214570662743000731348028261 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS002G036082F03AtanDown * q11EdgeS002G036082F03AtanH0) + ((q11EdgeS002G036082F03AtanDown * q11EdgeS002G036082F03AtanP6) / (13 : Rat))) + (q11EdgeS002G036082F03AtanUp - q11EdgeS002G036082F03AtanDown)) = N3.frac (593803396256437761522231153332020105233093851757256230210194977108664594721586793246444010240257452713967497196521154957746732224123214570662743000731348028261) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS002G036082F03AtanSeries.lo = N3.frac (593803396240813409760802849537838860900392527053754113824352362758650317609283142679920375682623906981426391091180295510604406155197679577971480121598832096411) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8f8d91159ac42718
  have hBridge52 : q11EdgeS002G036082F03AtanSeries.hi = N3.frac (593803396256437761522231153332020105233093851757256230210194977108664594721586793246444010240257452713967497196521154957746732224123214570662743000731348028261) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e9d861391eae010e
  have hInt53 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt54 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (593803396240813409760802849537838860900392527053754113824352362758650317609283142679920375682623906981426391091180295510604406155197679577971480121598832096411 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (593803396240813409760802849537838860900392527053754113824352362758650317609283142679920375682623906981426391091180295510604406155197679577971480121598832096411 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS002G036082F03AtanDown * q11EdgeS002G036082F03AtanH0) - ((q11EdgeS002G036082F03AtanDown * q11EdgeS002G036082F03AtanP6) / (13 : Rat))) = q11EdgeS002G036082F03AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt58 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (593803396256437761522231153332020105233093851757256230210194977108664594721586793246444010240257452713967497196521154957746732224123214570662743000731348028261 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (593803396256437761522231153332020105233093851757256230210194977108664594721586793246444010240257452713967497196521154957746732224123214570662743000731348028261 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS002G036082F03AtanDown * q11EdgeS002G036082F03AtanH0) + ((q11EdgeS002G036082F03AtanDown * q11EdgeS002G036082F03AtanP6) / (13 : Rat))) + (q11EdgeS002G036082F03AtanUp - q11EdgeS002G036082F03AtanDown)) = q11EdgeS002G036082F03AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_8e7220e7212f9001 : q11EdgeS002G036082F03AtanShifted.lo = N3.frac (593803396240813409760802849537838860900392527053754113824352362758650317609283142679920375682623906981426391091180295510604406155197679577971480121598832096411) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G036082F03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_0425e3ad41ce1df3 : q11EdgeS002G036082F03AtanShifted.hi = N3.frac (593803396256437761522231153332020105233093851757256230210194977108664594721586793246444010240257452713967497196521154957746732224123214570662743000731348028261) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G036082F03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G036082F03AtanShifted_exact : atanS q11EdgeS002G036082F03AtanReduced = q11EdgeS002G036082F03AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G036082F03AtanReduced q11EdgeS002G036082F03AtanRatio q11EdgeS002G036082F03AtanIndex q11EdgeS002G036082F03AtanSeries q11EdgeS002G036082F03AtanShifted
    q11EdgeS002G036082F03AtanIndex_exact q11EdgeS002G036082F03AtanRatio_exact q11EdgeS002G036082F03AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G036082F03AtanSeries.lo = N3.frac (593803396240813409760802849537838860900392527053754113824352362758650317609283142679920375682623906981426391091180295510604406155197679577971480121598832096411) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8f8d91159ac42718
  have hBridge5 : q11EdgeS002G036082F03AtanSeries.hi = N3.frac (593803396256437761522231153332020105233093851757256230210194977108664594721586793246444010240257452713967497196521154957746732224123214570662743000731348028261) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e9d861391eae010e
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt8 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt9 : ((0 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (593803396240813409760802849537838860900392527053754113824352362758650317609283142679920375682623906981426391091180295510604406155197679577971480121598832096411 : Int) * 1) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (593803396240813409760802849537838860900392527053754113824352362758650317609283142679920375682623906981426391091180295510604406155197679577971480121598832096411 : Int) * 1 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS002G036082F03AtanSeries.lo) = N3.frac (593803396240813409760802849537838860900392527053754113824352362758650317609283142679920375682623906981426391091180295510604406155197679577971480121598832096411) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt13 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt14 : ((0 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (593803396256437761522231153332020105233093851757256230210194977108664594721586793246444010240257452713967497196521154957746732224123214570662743000731348028261 : Int) * 1) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (593803396256437761522231153332020105233093851757256230210194977108664594721586793246444010240257452713967497196521154957746732224123214570662743000731348028261 : Int) * 1 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS002G036082F03AtanSeries.hi) = N3.frac (593803396256437761522231153332020105233093851757256230210194977108664594721586793246444010240257452713967497196521154957746732224123214570662743000731348028261) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS002G036082F03AtanShifted.lo = N3.frac (593803396240813409760802849537838860900392527053754113824352362758650317609283142679920375682623906981426391091180295510604406155197679577971480121598832096411) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8e7220e7212f9001
  have hBridge17 : q11EdgeS002G036082F03AtanShifted.hi = N3.frac (593803396256437761522231153332020105233093851757256230210194977108664594721586793246444010240257452713967497196521154957746732224123214570662743000731348028261) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0425e3ad41ce1df3
  have hInt18 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt19 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt20 : (593803396240813409760802849537838860900392527053754113824352362758650317609283142679920375682623906981426391091180295510604406155197679577971480121598832096411 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (593803396240813409760802849537838860900392527053754113824352362758650317609283142679920375682623906981426391091180295510604406155197679577971480121598832096411 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS002G036082F03AtanSeries.lo) = q11EdgeS002G036082F03AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt23 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt24 : (593803396256437761522231153332020105233093851757256230210194977108664594721586793246444010240257452713967497196521154957746732224123214570662743000731348028261 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (593803396256437761522231153332020105233093851757256230210194977108664594721586793246444010240257452713967497196521154957746732224123214570662743000731348028261 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS002G036082F03AtanSeries.hi) = q11EdgeS002G036082F03AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS002G036082F03AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_b391c84b8a24ec68 : q11EdgeS002G036082F03AtanPositive.lo = N3.frac (503371276339030796548490047750129063026925245406255790184329642435185497491983829205066299035795537567772820621504376027050621262194170391506677756957794410806527523317437423) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G036082F03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_da5267b490c28ad9 : q11EdgeS002G036082F03AtanPositive.hi = N3.frac (503371276339328807409835798263521807060574925705099327496206443421343055667020295319102529955440784399375387027928274906412646449976676175138589068183284417015993170614201361) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G036082F03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G036082F03AtanPositive_exact : atanP q11EdgeS002G036082F03AtanMagnitude = q11EdgeS002G036082F03AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G036082F03AtanMagnitude q11EdgeS002G036082F03AtanReduced q11EdgeS002G036082F03AtanShifted q11EdgeS002G036082F03AtanPositive
    q11EdgeS002G036082F03AtanReduced_exact q11EdgeS002G036082F03AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G036082F03AtanMagnitude = N3.frac (9888814165219003942783) (341946429650000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (341946429650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 341946429649999999999 rfl
  have hInt7 : (1 : Int) * 341946429650000000000 < (9888814165219003942783 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9546867735569003942782 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G036082F03AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G036082F03AtanShifted.lo = N3.frac (593803396240813409760802849537838860900392527053754113824352362758650317609283142679920375682623906981426391091180295510604406155197679577971480121598832096411) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8e7220e7212f9001
  have hBridge24 : q11EdgeS002G036082F03AtanShifted.hi = N3.frac (593803396256437761522231153332020105233093851757256230210194977108664594721586793246444010240257452713967497196521154957746732224123214570662743000731348028261) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0425e3ad41ce1df3
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt33 : ((157079632679489661923 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) - (593803396256437761522231153332020105233093851757256230210194977108664594721586793246444010240257452713967497196521154957746732224123214570662743000731348028261 : Int) * 100000000000000000000) * (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) = (503371276339030796548490047750129063026925245406255790184329642435185497491983829205066299035795537567772820621504376027050621262194170391506677756957794410806527523317437423 : Int) * 100000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G036082F03AtanShifted.hi) = N3.frac (503371276339030796548490047750129063026925245406255790184329642435185497491983829205066299035795537567772820621504376027050621262194170391506677756957794410806527523317437423) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt42 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt43 : ((314159265358979323847 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) - (593803396240813409760802849537838860900392527053754113824352362758650317609283142679920375682623906981426391091180295510604406155197679577971480121598832096411 : Int) * 200000000000000000000) * (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) = (503371276339328807409835798263521807060574925705099327496206443421343055667020295319102529955440784399375387027928274906412646449976676175138589068183284417015993170614201361 : Int) * 200000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G036082F03AtanShifted.lo) = N3.frac (503371276339328807409835798263521807060574925705099327496206443421343055667020295319102529955440784399375387027928274906412646449976676175138589068183284417015993170614201361) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G036082F03AtanPositive.lo = N3.frac (503371276339030796548490047750129063026925245406255790184329642435185497491983829205066299035795537567772820621504376027050621262194170391506677756957794410806527523317437423) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b391c84b8a24ec68
  have hBridge46 : q11EdgeS002G036082F03AtanPositive.hi = N3.frac (503371276339328807409835798263521807060574925705099327496206443421343055667020295319102529955440784399375387027928274906412646449976676175138589068183284417015993170614201361) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_da5267b490c28ad9
  have hInt47 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt48 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt49 : (503371276339030796548490047750129063026925245406255790184329642435185497491983829205066299035795537567772820621504376027050621262194170391506677756957794410806527523317437423 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) = (503371276339030796548490047750129063026925245406255790184329642435185497491983829205066299035795537567772820621504376027050621262194170391506677756957794410806527523317437423 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G036082F03AtanShifted.hi) = q11EdgeS002G036082F03AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt52 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt53 : (503371276339328807409835798263521807060574925705099327496206443421343055667020295319102529955440784399375387027928274906412646449976676175138589068183284417015993170614201361 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) = (503371276339328807409835798263521807060574925705099327496206443421343055667020295319102529955440784399375387027928274906412646449976676175138589068183284417015993170614201361 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G036082F03AtanShifted.lo) = q11EdgeS002G036082F03AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G036082F03AtanValue_exact : atanI q11EdgeS002G036082F03AtanArgument = q11EdgeS002G036082F03AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G036082F03AtanArgument q11EdgeS002G036082F03AtanMagnitude q11EdgeS002G036082F03AtanPositive q11EdgeS002G036082F03AtanValue
    q11EdgeS002G036082F03AtanMagnitude_exact q11EdgeS002G036082F03AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G036082F03AtanArgument = N3.frac (9888814165219003942783) (341946429650000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (341946429650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 341946429649999999999 rfl
  have hInt7 : (0 : Int) * 341946429650000000000 ≤ (9888814165219003942783 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9888814165219003942783 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G036082F03AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G036082F03AtanPositive.lo = N3.frac (503371276339030796548490047750129063026925245406255790184329642435185497491983829205066299035795537567772820621504376027050621262194170391506677756957794410806527523317437423) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b391c84b8a24ec68
  have hBridge10 : q11EdgeS002G036082F03AtanPositive.hi = N3.frac (503371276339328807409835798263521807060574925705099327496206443421343055667020295319102529955440784399375387027928274906412646449976676175138589068183284417015993170614201361) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_da5267b490c28ad9
  have hInt11 : 0 < ((95462799072265625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt12 : (1689103831445 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) ≤ (503371276339030796548490047750129063026925245406255790184329642435185497491983829205066299035795537567772820621504376027050621262194170391506677756957794410806527523317437423 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 104029737640331370011094070880913442091744056598769096065260321010720988932706646233324095170502997317928850997000284546328938534086449256864375556135090168901416527748661248 rfl
  have hInt13 : (503371276339030796548490047750129063026925245406255790184329642435185497491983829205066299035795537567772820621504376027050621262194170391506677756957794410806527523317437423 : Int) * 1099511627776 < ((1689103831445 : Int)+1) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 223636662210072431177226217771529233045141812210141689362017144935702004087401276710491241071320008812874906084168478561693708846156678587773810055561447431098583472251338751 rfl
  have hBridge14 : (rdn q11EdgeS002G036082F03AtanPositive.lo) = N3.frac (1689103831445) 1099511627776 := root129_rdn_cert (1689103831445 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((95462799072265625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt16 : ((1689103831447 : Int)-1) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) < (503371276339328807409835798263521807060574925705099327496206443421343055667020295319102529955440784399375387027928274906412646449976676175138589068183284417015993170614201361 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 104029745043121553743617463053942870478314027909311140499681687704058781115240223188475559205324339413400933831594088056961293171100584435831248055028474047319828135344603135 rfl
  have hInt17 : (503371276339328807409835798263521807060574925705099327496206443421343055667020295319102529955440784399375387027928274906412646449976676175138589068183284417015993170614201361 : Int) * 1099511627776 ≤ (1689103831447 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 223636654807282247444702825598499804658571840899599644927595778242364211904867699755339777036498666717402823249574675051061354209142543408806937556668063552680171864655396864 rfl
  have hBridge18 : (rup q11EdgeS002G036082F03AtanPositive.hi) = N3.frac (1689103831447) 1099511627776 := root129_rup_cert (1689103831447 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G036082F03AtanValue.lo = N3.frac (1689103831445) (1099511627776) := rfl
  have hBridge20 : q11EdgeS002G036082F03AtanValue.hi = N3.frac (1689103831447) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1689103831445 : Int) * 1099511627776 = (1689103831445 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G036082F03AtanPositive.lo) = q11EdgeS002G036082F03AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1689103831447 : Int) * 1099511627776 = (1689103831447 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G036082F03AtanPositive.hi) = q11EdgeS002G036082F03AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G036082F03 : EV := ⟨⟨((5347642652755 : Rat) / 1099511627776), ((5347642652763 : Rat) / 1099511627776)⟩, ⟨((1949633413507 : Rat) / 1099511627776), ((487408353377 : Rat) / 274877906944)⟩, ⟨((1689103831445 : Rat) / 1099511627776), ((1689103831447 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS002G036082F03AtU_exact : edge q11EdgeS002G036082F03U q11EdgeS002G036082Y = q11EdgeS002G036082F03 := by
  refine q11Edge082_exact q11EdgeS002G036082F03U q11EdgeS002G036082Y q11EdgeS002G036082F03LogArgument q11EdgeS002G036082F03AtanArgument q11EdgeS002G036082F03LogValue q11EdgeS002G036082F03AtanValue q11EdgeS002G036082F03
    q11EdgeS002G036082F03LogArgument_exact q11EdgeS002G036082F03AtanArgument_exact q11EdgeS002G036082F03LogValue_exact q11EdgeS002G036082F03AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G036082F03U = N3.frac (29666442495657011828349) (5040134484344442005000) := rfl
  have hBridge5 : q11EdgeS002G036082Y = N3.frac (205167857790000000) (1008026896868888401) := rfl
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
  have hInt17 : 0 < (5040134484344442005000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5040134484344442004999 rfl
  have hInt18 : (0 : Int) * 5040134484344442005000 ≤ (29666442495657011828349 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 29666442495657011828349 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G036082F03U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1008026896868888401 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1008026896868888400 rfl
  have hInt22 : (0 : Int) * 1008026896868888401 ≤ (205167857790000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 205167857790000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G036082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G036082F03LogValue.lo = N3.frac (1949633413507) (549755813888) := rfl
  have hBridge25 : q11EdgeS002G036082F03LogValue.hi = N3.frac (487408353377) (137438953472) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1949633413507 : Int) * (1099511627776 : Int) = (1949633413507 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G036082F03LogValue.lo) = N3.frac (1949633413507) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (487408353377 : Int) * (274877906944 : Int) = (487408353377 : Int) * 2 * 137438953472 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G036082F03LogValue.hi) = N3.frac (487408353377) (274877906944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G036082F03AtanValue.lo = N3.frac (1689103831445) (1099511627776) := rfl
  have hBridge37 : q11EdgeS002G036082F03AtanValue.hi = N3.frac (1689103831447) (1099511627776) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1949633413507 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (850121785731 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G036082F03LogValue.lo) - (1 : Rat)) = N3.frac (850121785731) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5040134484344442005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5541686471091507817175979130880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (29666442495657011828349 : Int) * (850121785731 : Int) * (5541686471091507817175979130880000 : Int) = (25220089070693963107607441129488119 : Int) * 5040134484344442005000 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS002G036082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G036082F03LogValue.lo) - (1 : Rat))) = N3.frac (25220089070693963107607441129488119) (5541686471091507817175979130880000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1008026896868888401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (8658885111080480964337467392 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (205167857790000000 : Int) * (1689103831445 : Int) * (8658885111080480964337467392 : Int) = (2707420427206655392238671875 : Int) * 1008026896868888401 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS002G036082Y * q11EdgeS002G036082F03AtanValue.lo) = N3.frac (2707420427206655392238671875) (8658885111080480964337467392) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (5541686471091507817175979130880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (8658885111080480964337467392 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (5541686471091507817175979130880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((25220089070693963107607441129488119 : Int) * 8658885111080480964337467392 + (2707420427206655392238671875 : Int) * 5541686471091507817175979130880000) * (5541686471091507817175979130880000 : Int) = (26952838144106222558640191129488119 : Int) * 5541686471091507817175979130880000 * 8658885111080480964337467392 := rfl
  have hBridge57 : ((q11EdgeS002G036082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G036082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS002G036082Y * q11EdgeS002G036082F03AtanValue.lo)) = N3.frac (26952838144106222558640191129488119) (5541686471091507817175979130880000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((487408353377 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (212530446433 : Int) * 274877906944 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G036082F03LogValue.hi) - (1 : Rat)) = N3.frac (212530446433) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5040134484344442005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (1385421617772876954293994782720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (29666442495657011828349 : Int) * (212530446433 : Int) * (1385421617772876954293994782720000 : Int) = (6305022267680907387525774535329117 : Int) * 5040134484344442005000 * 274877906944 := rfl
  have hBridge67 : (q11EdgeS002G036082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G036082F03LogValue.hi) - (1 : Rat))) = N3.frac (6305022267680907387525774535329117) (1385421617772876954293994782720000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1008026896868888401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (8658885111080480964337467392 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (205167857790000000 : Int) * (1689103831447 : Int) * (8658885111080480964337467392 : Int) = (2707420427209861140016640625 : Int) * 1008026896868888401 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS002G036082Y * q11EdgeS002G036082F03AtanValue.hi) = N3.frac (2707420427209861140016640625) (8658885111080480964337467392) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (1385421617772876954293994782720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (8658885111080480964337467392 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1385421617772876954293994782720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((6305022267680907387525774535329117 : Int) * 8658885111080480964337467392 + (2707420427209861140016640625 : Int) * 1385421617772876954293994782720000) * (1385421617772876954293994782720000 : Int) = (6738209536034485169928437035329117 : Int) * 1385421617772876954293994782720000 * 8658885111080480964337467392 := rfl
  have hBridge77 : ((q11EdgeS002G036082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G036082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS002G036082Y * q11EdgeS002G036082F03AtanValue.hi)) = N3.frac (6738209536034485169928437035329117) (1385421617772876954293994782720000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (5541686471091507817175979130880000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (5347642652755 : Int) * 5541686471091507817175979130880000 ≤ (26952838144106222558640191129488119 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5010142305235569755595177767993344 rfl
  have hInt80 : (26952838144106222558640191129488119 : Int) * 1099511627776 < ((5347642652755 : Int)+1) * 5541686471091507817175979130880000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 531544165855938061580801362886655 rfl
  have hBridge81 : (rdn ((q11EdgeS002G036082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G036082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS002G036082Y * q11EdgeS002G036082F03AtanValue.lo))) = N3.frac (5347642652755) 1099511627776 := root129_rdn_cert (5347642652755 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (1385421617772876954293994782720000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((5347642652763 : Int)-1) * 1385421617772876954293994782720000 < (6738209536034485169928437035329117 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 273194984794483435272454686113791 rfl
  have hInt84 : (6738209536034485169928437035329117 : Int) * 1099511627776 ≤ (5347642652763 : Int) * 1385421617772876954293994782720000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1112226632978393519021540096606208 rfl
  have hBridge85 : (rup ((q11EdgeS002G036082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G036082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS002G036082Y * q11EdgeS002G036082F03AtanValue.hi))) = N3.frac (5347642652763) 1099511627776 := root129_rup_cert (5347642652763 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G036082F03.g.lo = N3.frac (5347642652755) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (5347642652755 : Int) * 1099511627776 = (5347642652755 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G036082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G036082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS002G036082Y * q11EdgeS002G036082F03AtanValue.lo))) = q11EdgeS002G036082F03.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G036082F03.g.hi = N3.frac (5347642652763) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (5347642652763 : Int) * 1099511627776 = (5347642652763 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G036082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G036082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS002G036082Y * q11EdgeS002G036082F03AtanValue.hi))) = q11EdgeS002G036082F03.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G036082F03.l.lo = N3.frac (1949633413507) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1949633413507 : Int) * 1099511627776 = (1949633413507 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G036082F03LogValue.lo) = q11EdgeS002G036082F03.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G036082F03.l.hi = N3.frac (487408353377) (274877906944) := rfl
  have hInt102 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (487408353377 : Int) * 274877906944 = (487408353377 : Int) * 274877906944 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G036082F03LogValue.hi) = q11EdgeS002G036082F03.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G036082F03.a.lo = N3.frac (1689103831445) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1689103831445 : Int) * 1099511627776 = (1689103831445 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS002G036082F03AtanValue.lo = q11EdgeS002G036082F03.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G036082F03.a.hi = N3.frac (1689103831447) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1689103831447 : Int) * 1099511627776 = (1689103831447 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS002G036082F03AtanValue.hi = q11EdgeS002G036082F03.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G036082F03_exact : edge (q11EdgeS002G036082X + frequencyEdge 3) q11EdgeS002G036082Y = q11EdgeS002G036082F03 := by
  rw [q11EdgeS002G036082F03U_exact]
  exact q11EdgeS002G036082F03AtU_exact

end Li2Lean.P0.Q11Data
end
