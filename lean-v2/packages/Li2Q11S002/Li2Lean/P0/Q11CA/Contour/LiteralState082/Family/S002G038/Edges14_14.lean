/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S002G038.Coordinates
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
def q11EdgeS002G038082E0U : Rat := ((3006440473248948785809 : Rat) / 1260383001005667205000)
def q11EdgeS002G038082E0LogArgument : Rat := ((9106746188656637376958371793269775359784481 : Rat) / 1588565309224051698690396527212512025000000)
def q11EdgeS002G038082E0AtanArgument : Rat := ((3006440473248948785809 : Rat) / 260886698525000000000)
theorem q11EdgeS002G038082E0U_exact : q11EdgeS002G038082X = q11EdgeS002G038082E0U := by
  have hBridge1 : q11EdgeS002G038082X = N3.frac (3006440473248948785809) (1260383001005667205000) := rfl
  have hBridge2 : q11EdgeS002G038082E0U = N3.frac (3006440473248948785809) (1260383001005667205000) := rfl
  have hInt3 : (1260383001005667205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1260383001005667205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (3006440473248948785809 : Int) * 1260383001005667205000 = (3006440473248948785809 : Int) * 1260383001005667205000 := rfl
  have hBridge6 : q11EdgeS002G038082X = q11EdgeS002G038082E0U := by simpa only [hBridge1, hBridge2] using N3.eq hInt3 hInt4 hInt5
  exact hBridge6
theorem q11EdgeS002G038082E0LogArgument_exact : q11EdgeS002G038082E0U ^ 2 + q11EdgeS002G038082Y ^ 2 = q11EdgeS002G038082E0LogArgument := by
  have hBridge1 : q11EdgeS002G038082E0U = N3.frac (3006440473248948785809) (1260383001005667205000) := rfl
  have hInt2 : (1260383001005667205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1260383001005667205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1588565309224051698690396527212512025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (3006440473248948785809 : Int) * (3006440473248948785809 : Int) * (1588565309224051698690396527212512025000000 : Int) = (9038684319189363139782746793269775359784481 : Int) * 1260383001005667205000 * 1260383001005667205000 := rfl
  have hBridge6 : (q11EdgeS002G038082E0U * q11EdgeS002G038082E0U) = N3.frac (9038684319189363139782746793269775359784481) (1588565309224051698690396527212512025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G038082E0U ^ 2) = (q11EdgeS002G038082E0U * q11EdgeS002G038082E0U) := pow_two q11EdgeS002G038082E0U
  have hBridge8 : (q11EdgeS002G038082E0U ^ 2) = N3.frac (9038684319189363139782746793269775359784481) (1588565309224051698690396527212512025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G038082Y = N3.frac (52177339705000000) (252076600201133441) := rfl
  have hInt10 : (252076600201133441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (252076600201133441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (63542612368962067947615861088500481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (52177339705000000 : Int) * (52177339705000000 : Int) * (63542612368962067947615861088500481 : Int) = (2722474778690969487025000000000000 : Int) * 252076600201133441 * 252076600201133441 := rfl
  have hBridge14 : (q11EdgeS002G038082Y * q11EdgeS002G038082Y) = N3.frac (2722474778690969487025000000000000) (63542612368962067947615861088500481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS002G038082Y ^ 2) = (q11EdgeS002G038082Y * q11EdgeS002G038082Y) := pow_two q11EdgeS002G038082Y
  have hBridge16 : (q11EdgeS002G038082Y ^ 2) = N3.frac (2722474778690969487025000000000000) (63542612368962067947615861088500481) := hBridge15.trans hBridge14
  have hInt17 : (1588565309224051698690396527212512025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (63542612368962067947615861088500481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1588565309224051698690396527212512025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((9038684319189363139782746793269775359784481 : Int) * 63542612368962067947615861088500481 + (2722474778690969487025000000000000 : Int) * 1588565309224051698690396527212512025000000) * (1588565309224051698690396527212512025000000 : Int) = (9106746188656637376958371793269775359784481 : Int) * 1588565309224051698690396527212512025000000 * 63542612368962067947615861088500481 := rfl
  have hBridge21 : ((q11EdgeS002G038082E0U ^ 2) + (q11EdgeS002G038082Y ^ 2)) = N3.frac (9106746188656637376958371793269775359784481) (1588565309224051698690396527212512025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G038082E0LogArgument = N3.frac (9106746188656637376958371793269775359784481) (1588565309224051698690396527212512025000000) := rfl
  have hInt23 : (1588565309224051698690396527212512025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1588565309224051698690396527212512025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (9106746188656637376958371793269775359784481 : Int) * 1588565309224051698690396527212512025000000 = (9106746188656637376958371793269775359784481 : Int) * 1588565309224051698690396527212512025000000 := rfl
  have hBridge26 : ((q11EdgeS002G038082E0U ^ 2) + (q11EdgeS002G038082Y ^ 2)) = q11EdgeS002G038082E0LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G038082E0AtanArgument_exact : q11EdgeS002G038082E0U / q11EdgeS002G038082Y = q11EdgeS002G038082E0AtanArgument := by
  have hBridge1 : q11EdgeS002G038082E0U = N3.frac (3006440473248948785809) (1260383001005667205000) := rfl
  have hBridge2 : q11EdgeS002G038082Y = N3.frac (52177339705000000) (252076600201133441) := rfl
  have hInt3 : (1260383001005667205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (252076600201133441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (260886698525000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (52177339705000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (3006440473248948785809 : Int) * 252076600201133441 * (260886698525000000000 : Int) = (3006440473248948785809 : Int) * 1260383001005667205000 * (52177339705000000 : Int) := rfl
  have hBridge8 : (q11EdgeS002G038082E0U / q11EdgeS002G038082Y) = N3.frac (3006440473248948785809) (260886698525000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G038082E0AtanArgument = N3.frac (3006440473248948785809) (260886698525000000000) := rfl
  have hInt10 : (260886698525000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (260886698525000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3006440473248948785809 : Int) * 260886698525000000000 = (3006440473248948785809 : Int) * 260886698525000000000 := rfl
  have hBridge13 : (q11EdgeS002G038082E0U / q11EdgeS002G038082Y) = q11EdgeS002G038082E0AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G038082E0LogK : Int := 3
def q11EdgeS002G038082E0LogDown : Rat := ((393947185689 : Rat) / 549755813888)
def q11EdgeS002G038082E0LogUp : Rat := ((787894371379 : Rat) / 1099511627776)
def q11EdgeS002G038082E0LogY : Rat := ((-155808628199 : Rat) / 943702999577)
theorem q11EdgeS002G038082E0LogK_exact : logRed q11EdgeS002G038082E0LogArgument = q11EdgeS002G038082E0LogK := by
  have hBridge1 : q11EdgeS002G038082E0LogArgument = N3.frac (9106746188656637376958371793269775359784481) (1588565309224051698690396527212512025000000) := rfl
  have hInt2 : (1588565309224051698690396527212512025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-159849645111215189240025118518515168946079 : Int) * 9106746188656637376958371793269775359784481 + (916367830722508395929122348257299883321174 : Int) * 1588565309224051698690396527212512025000000 = 1 := rfl
  have hBridge4 : q11EdgeS002G038082E0LogArgument.num = (9106746188656637376958371793269775359784481 : Int) ∧ q11EdgeS002G038082E0LogArgument.den = (1588565309224051698690396527212512025000000 : Nat) := N3.canonical hInt2 (-159849645111215189240025118518515168946079) (916367830722508395929122348257299883321174) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 142 ≤ 9106746188656637376958371793269775359784481 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (9106746188656637376958371793269775359784481 : Nat) < 2 ^ (142 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 9106746188656637376958371793269775359784481 = 142 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 140 ≤ 1588565309224051698690396527212512025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (1588565309224051698690396527212512025000000 : Nat) < 2 ^ (140 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 1588565309224051698690396527212512025000000 = 140 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (1588565309224051698690396527212512025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (6354261236896206794761586108850048100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (9106746188656637376958371793269775359784481 : Int) * 1 * (6354261236896206794761586108850048100000000 : Int) = (9106746188656637376958371793269775359784481 : Int) * 1588565309224051698690396527212512025000000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS002G038082E0LogArgument / pow2z (2 : Int)) = N3.frac (9106746188656637376958371793269775359784481) (6354261236896206794761586108850048100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (6354261236896206794761586108850048100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6354261236896206794761586108850048099999999 rfl
  have hInt41 : (4 : Int) * 6354261236896206794761586108850048100000000 < (9106746188656637376958371793269775359784481 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1903193618385084951828770944409133679353442 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS002G038082E0LogArgument / pow2z (2 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (142 : Int) - 140 = 2 := rfl
  have he : (Nat.log2 q11EdgeS002G038082E0LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G038082E0LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 9106746188656637376958371793269775359784481 : Int) - (Nat.log2 1588565309224051698690396527212512025000000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS002G038082E0LogArgument (2) he hBridge42
theorem q11EdgeS002G038082E0LogDown_exact : rdn (q11EdgeS002G038082E0LogArgument / pow2z q11EdgeS002G038082E0LogK) = q11EdgeS002G038082E0LogDown := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G038082E0LogK = pow2z (3 : Int) := by simp only [q11EdgeS002G038082E0LogK]
  have hBridge8 : pow2z q11EdgeS002G038082E0LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G038082E0LogArgument = N3.frac (9106746188656637376958371793269775359784481) (1588565309224051698690396527212512025000000) := rfl
  have hInt10 : (1588565309224051698690396527212512025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (12708522473792413589523172217700096200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9106746188656637376958371793269775359784481 : Int) * 1 * (12708522473792413589523172217700096200000000 : Int) = (9106746188656637376958371793269775359784481 : Int) * 1588565309224051698690396527212512025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS002G038082E0LogArgument / pow2z q11EdgeS002G038082E0LogK) = N3.frac (9106746188656637376958371793269775359784481) (12708522473792413589523172217700096200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (12708522473792413589523172217700096200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (787894371378 : Int) * 12708522473792413589523172217700096200000000 ≤ (9106746188656637376958371793269775359784481 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 884164303317984979403406909364189253344256 rfl
  have hInt18 : (9106746188656637376958371793269775359784481 : Int) * 1099511627776 < ((787894371378 : Int)+1) * 12708522473792413589523172217700096200000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11824358170474428610119765308335906946655743 rfl
  have hBridge19 : (rdn (q11EdgeS002G038082E0LogArgument / pow2z q11EdgeS002G038082E0LogK)) = N3.frac (787894371378) 1099511627776 := root129_rdn_cert (787894371378 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G038082E0LogDown = N3.frac (393947185689) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (787894371378 : Int) * 549755813888 = (393947185689 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS002G038082E0LogArgument / pow2z q11EdgeS002G038082E0LogK)) = q11EdgeS002G038082E0LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G038082E0LogUp_exact : rup (q11EdgeS002G038082E0LogArgument / pow2z q11EdgeS002G038082E0LogK) = q11EdgeS002G038082E0LogUp := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G038082E0LogK = pow2z (3 : Int) := by simp only [q11EdgeS002G038082E0LogK]
  have hBridge8 : pow2z q11EdgeS002G038082E0LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G038082E0LogArgument = N3.frac (9106746188656637376958371793269775359784481) (1588565309224051698690396527212512025000000) := rfl
  have hInt10 : (1588565309224051698690396527212512025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (12708522473792413589523172217700096200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9106746188656637376958371793269775359784481 : Int) * 1 * (12708522473792413589523172217700096200000000 : Int) = (9106746188656637376958371793269775359784481 : Int) * 1588565309224051698690396527212512025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS002G038082E0LogArgument / pow2z q11EdgeS002G038082E0LogK) = N3.frac (9106746188656637376958371793269775359784481) (12708522473792413589523172217700096200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (12708522473792413589523172217700096200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((787894371379 : Int)-1) * 12708522473792413589523172217700096200000000 < (9106746188656637376958371793269775359784481 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 884164303317984979403406909364189253344255 rfl
  have hInt18 : (9106746188656637376958371793269775359784481 : Int) * 1099511627776 ≤ (787894371379 : Int) * 12708522473792413589523172217700096200000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 11824358170474428610119765308335906946655744 rfl
  have hBridge19 : (rup (q11EdgeS002G038082E0LogArgument / pow2z q11EdgeS002G038082E0LogK)) = N3.frac (787894371379) 1099511627776 := root129_rup_cert (787894371379 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G038082E0LogUp = N3.frac (787894371379) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (787894371379 : Int) * 1099511627776 = (787894371379 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS002G038082E0LogArgument / pow2z q11EdgeS002G038082E0LogK)) = q11EdgeS002G038082E0LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G038082E0LogY_exact : logCoordinate q11EdgeS002G038082E0LogDown = q11EdgeS002G038082E0LogY := by
  have hBridge1 : q11EdgeS002G038082E0LogDown = N3.frac (393947185689) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((393947185689 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-155808628199 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS002G038082E0LogDown - (1 : Rat)) = N3.frac (-155808628199) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((393947185689 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (943702999577 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS002G038082E0LogDown + (1 : Rat)) = N3.frac (943702999577) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (943702999577 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (943702999577 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-155808628199 : Int) * 549755813888 * (943702999577 : Int) = (-155808628199 : Int) * 549755813888 * (943702999577 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G038082E0LogDown - (1 : Rat)) / (q11EdgeS002G038082E0LogDown + (1 : Rat))) = N3.frac (-155808628199) (943702999577) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G038082E0LogDown = ((q11EdgeS002G038082E0LogDown - (1 : Rat)) / (q11EdgeS002G038082E0LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G038082E0LogDown = N3.frac (-155808628199) (943702999577) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G038082E0LogY = N3.frac (-155808628199) (943702999577) := rfl
  have hInt23 : (943702999577 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (943702999577 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-155808628199 : Int) * 943702999577 = (-155808628199 : Int) * 943702999577 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G038082E0LogDown = q11EdgeS002G038082E0LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G038082E0LogH0 : Rat := ((279867280293892573866546728791800489484951272476238831175873238947505873089803006811979109754348058704534756531329260435956 : Rat) / 277305544843436897974732035488274003082631777236622064223792402622564708627911954264017024404144603033964021341898881496255)
def q11EdgeS002G038082E0LogH1 : Rat := ((105524006138755497931377229688013744091066320685853993141087348417145285927287338246194017096996101 : Rat) / 311377969763253210393439277593409337553857871383121729361021512051295082046741301555820973972162095)
def q11EdgeS002G038082E0LogH2 : Rat := ((71318426192690867748593293672097163391149599937653884046424190189193439136 : Rat) / 349636860339830788417203787642901032186014465922994196746703715838831249055)
def q11EdgeS002G038082E0LogH3 : Rat := ((80221181917497837948895645649411990088401387767055 : Rat) / 549635248382332430559053865177085580066470429819413)
def q11EdgeS002G038082E0LogH4 : Rat := ((10014815823108187845820628 : Rat) / 88166959789652098955713971)
def q11EdgeS002G038082E0LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G038082E0LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G038082E0LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G038082E0LogP1 : Rat := ((24276328621254217983601 : Rat) / 890575351410627262178929)
def q11EdgeS002G038082E0LogP2 : Rat := ((589340131327126720263596356671628158304927201 : Rat) / 793124456540162237458952186402720894756811587041)
def q11EdgeS002G038082E0LogP3 : Rat := ((14307014697790445972670135584797190811125054369047651636141316830801 : Rat) / 706337091595617754378189469985658650880837304894937771205462052199659089)
def q11EdgeS002G038082E0LogP4 : Rat := ((347321790392674969454508353854377348790791781388026058887245717085827464756432113909694401 : Rat) / 629046403562127697764523793117998661724965396733579251234386893032919357670184447587517119135681)
def q11EdgeS002G038082E0LogP5 : Rat := ((8431697920894953634933096912893925879199667869758675482318981399206300488148624092694412460952915476228339518001 : Rat) / 560213221905933127221680879774290915318448034821458715603621015399120623490731220735387928089181016230230346145250265649)
def q11EdgeS002G038082E0LogP6 : Rat := ((204690669562791846105976985125062634130001697454927524647990225160710186802763165695159567447057608559858742091521976127539638462301601 : Rat) / 498912086963756105305646237483521127905954530072203091795734802316968615719837845649157679768248160845849606431223871033196674292645007820309921)
theorem q11EdgeS002G038082E0LogH6_exact : hsum (q11EdgeS002G038082E0LogY ^ 2) 6 0 = q11EdgeS002G038082E0LogH6 := by
  have hBridge1 : q11EdgeS002G038082E0LogY = N3.frac (-155808628199) (943702999577) := rfl
  have hInt2 : (943702999577 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (943702999577 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (890575351410627262178929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-155808628199 : Int) * (-155808628199 : Int) * (890575351410627262178929 : Int) = (24276328621254217983601 : Int) * 943702999577 * 943702999577 := rfl
  have hBridge6 : (q11EdgeS002G038082E0LogY * q11EdgeS002G038082E0LogY) = N3.frac (24276328621254217983601) (890575351410627262178929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G038082E0LogY ^ 2) = (q11EdgeS002G038082E0LogY * q11EdgeS002G038082E0LogY) := pow_two q11EdgeS002G038082E0LogY
  have hBridge8 : (q11EdgeS002G038082E0LogY ^ 2) = N3.frac (24276328621254217983601) (890575351410627262178929) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G038082E0LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G038082E0LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G038082E0LogH5_exact : hsum (q11EdgeS002G038082E0LogY ^ 2) 5 1 = q11EdgeS002G038082E0LogH5 := by
  have hBridge1 : q11EdgeS002G038082E0LogY = N3.frac (-155808628199) (943702999577) := rfl
  have hInt2 : (943702999577 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (943702999577 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (890575351410627262178929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-155808628199 : Int) * (-155808628199 : Int) * (890575351410627262178929 : Int) = (24276328621254217983601 : Int) * 943702999577 * 943702999577 := rfl
  have hBridge6 : (q11EdgeS002G038082E0LogY * q11EdgeS002G038082E0LogY) = N3.frac (24276328621254217983601) (890575351410627262178929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G038082E0LogY ^ 2) = (q11EdgeS002G038082E0LogY * q11EdgeS002G038082E0LogY) := pow_two q11EdgeS002G038082E0LogY
  have hBridge8 : (q11EdgeS002G038082E0LogY ^ 2) = N3.frac (24276328621254217983601) (890575351410627262178929) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G038082E0LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G038082E0LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (890575351410627262178929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (24276328621254217983601 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 890575351410627262178929 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G038082E0LogY ^ 2) * q11EdgeS002G038082E0LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G038082E0LogY ^ 2) * q11EdgeS002G038082E0LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G038082E0LogY ^ 2) * q11EdgeS002G038082E0LogH6)) = q11EdgeS002G038082E0LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G038082E0LogY ^ 2) 5 0 q11EdgeS002G038082E0LogH6 q11EdgeS002G038082E0LogH5 q11EdgeS002G038082E0LogH6_exact hBridge32
theorem q11EdgeS002G038082E0LogH4_exact : hsum (q11EdgeS002G038082E0LogY ^ 2) 4 2 = q11EdgeS002G038082E0LogH4 := by
  have hBridge1 : q11EdgeS002G038082E0LogY = N3.frac (-155808628199) (943702999577) := rfl
  have hInt2 : (943702999577 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (943702999577 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (890575351410627262178929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-155808628199 : Int) * (-155808628199 : Int) * (890575351410627262178929 : Int) = (24276328621254217983601 : Int) * 943702999577 * 943702999577 := rfl
  have hBridge6 : (q11EdgeS002G038082E0LogY * q11EdgeS002G038082E0LogY) = N3.frac (24276328621254217983601) (890575351410627262178929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G038082E0LogY ^ 2) = (q11EdgeS002G038082E0LogY * q11EdgeS002G038082E0LogY) := pow_two q11EdgeS002G038082E0LogY
  have hBridge8 : (q11EdgeS002G038082E0LogY ^ 2) = N3.frac (24276328621254217983601) (890575351410627262178929) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G038082E0LogH4 = N3.frac (10014815823108187845820628) (88166959789652098955713971) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G038082E0LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (890575351410627262178929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (9796328865516899883968219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (24276328621254217983601 : Int) * (1 : Int) * (9796328865516899883968219 : Int) = (24276328621254217983601 : Int) * 890575351410627262178929 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G038082E0LogY ^ 2) * q11EdgeS002G038082E0LogH5) = N3.frac (24276328621254217983601) (9796328865516899883968219) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (9796328865516899883968219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (88166959789652098955713971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 9796328865516899883968219 + (24276328621254217983601 : Int) * 9) * (88166959789652098955713971 : Int) = (10014815823108187845820628 : Int) * 9 * 9796328865516899883968219 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G038082E0LogY ^ 2) * q11EdgeS002G038082E0LogH5)) = N3.frac (10014815823108187845820628) (88166959789652098955713971) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (88166959789652098955713971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (88166959789652098955713971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (10014815823108187845820628 : Int) * 88166959789652098955713971 = (10014815823108187845820628 : Int) * 88166959789652098955713971 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G038082E0LogY ^ 2) * q11EdgeS002G038082E0LogH5)) = q11EdgeS002G038082E0LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G038082E0LogY ^ 2) 4 1 q11EdgeS002G038082E0LogH5 q11EdgeS002G038082E0LogH4 q11EdgeS002G038082E0LogH5_exact hBridge32
theorem q11EdgeS002G038082E0LogH3_exact : hsum (q11EdgeS002G038082E0LogY ^ 2) 3 3 = q11EdgeS002G038082E0LogH3 := by
  have hBridge1 : q11EdgeS002G038082E0LogY = N3.frac (-155808628199) (943702999577) := rfl
  have hInt2 : (943702999577 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (943702999577 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (890575351410627262178929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-155808628199 : Int) * (-155808628199 : Int) * (890575351410627262178929 : Int) = (24276328621254217983601 : Int) * 943702999577 * 943702999577 := rfl
  have hBridge6 : (q11EdgeS002G038082E0LogY * q11EdgeS002G038082E0LogY) = N3.frac (24276328621254217983601) (890575351410627262178929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G038082E0LogY ^ 2) = (q11EdgeS002G038082E0LogY * q11EdgeS002G038082E0LogY) := pow_two q11EdgeS002G038082E0LogY
  have hBridge8 : (q11EdgeS002G038082E0LogY ^ 2) = N3.frac (24276328621254217983601) (890575351410627262178929) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G038082E0LogH3 = N3.frac (80221181917497837948895645649411990088401387767055) (549635248382332430559053865177085580066470429819413) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G038082E0LogH4 = N3.frac (10014815823108187845820628) (88166959789652098955713971) := rfl
  have hInt19 : (890575351410627262178929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (88166959789652098955713971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (78519321197476061508436266453869368580924347117059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (24276328621254217983601 : Int) * (10014815823108187845820628 : Int) * (78519321197476061508436266453869368580924347117059 : Int) = (243122960003110920065625599363231643925291521428 : Int) * 890575351410627262178929 * 88166959789652098955713971 := rfl
  have hBridge23 : ((q11EdgeS002G038082E0LogY ^ 2) * q11EdgeS002G038082E0LogH4) = N3.frac (243122960003110920065625599363231643925291521428) (78519321197476061508436266453869368580924347117059) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (78519321197476061508436266453869368580924347117059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549635248382332430559053865177085580066470429819413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 78519321197476061508436266453869368580924347117059 + (243122960003110920065625599363231643925291521428 : Int) * 7) * (549635248382332430559053865177085580066470429819413 : Int) = (80221181917497837948895645649411990088401387767055 : Int) * 7 * 78519321197476061508436266453869368580924347117059 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G038082E0LogY ^ 2) * q11EdgeS002G038082E0LogH4)) = N3.frac (80221181917497837948895645649411990088401387767055) (549635248382332430559053865177085580066470429819413) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (549635248382332430559053865177085580066470429819413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (549635248382332430559053865177085580066470429819413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (80221181917497837948895645649411990088401387767055 : Int) * 549635248382332430559053865177085580066470429819413 = (80221181917497837948895645649411990088401387767055 : Int) * 549635248382332430559053865177085580066470429819413 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G038082E0LogY ^ 2) * q11EdgeS002G038082E0LogH4)) = q11EdgeS002G038082E0LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G038082E0LogY ^ 2) 3 2 q11EdgeS002G038082E0LogH4 q11EdgeS002G038082E0LogH3 q11EdgeS002G038082E0LogH4_exact hBridge32
theorem q11EdgeS002G038082E0LogH2_exact : hsum (q11EdgeS002G038082E0LogY ^ 2) 2 4 = q11EdgeS002G038082E0LogH2 := by
  have hBridge1 : q11EdgeS002G038082E0LogY = N3.frac (-155808628199) (943702999577) := rfl
  have hInt2 : (943702999577 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (943702999577 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (890575351410627262178929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-155808628199 : Int) * (-155808628199 : Int) * (890575351410627262178929 : Int) = (24276328621254217983601 : Int) * 943702999577 * 943702999577 := rfl
  have hBridge6 : (q11EdgeS002G038082E0LogY * q11EdgeS002G038082E0LogY) = N3.frac (24276328621254217983601) (890575351410627262178929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G038082E0LogY ^ 2) = (q11EdgeS002G038082E0LogY * q11EdgeS002G038082E0LogY) := pow_two q11EdgeS002G038082E0LogY
  have hBridge8 : (q11EdgeS002G038082E0LogY ^ 2) = N3.frac (24276328621254217983601) (890575351410627262178929) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G038082E0LogH2 = N3.frac (71318426192690867748593293672097163391149599937653884046424190189193439136) (349636860339830788417203787642901032186014465922994196746703715838831249055) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G038082E0LogH3 = N3.frac (80221181917497837948895645649411990088401387767055) (549635248382332430559053865177085580066470429819413) := rfl
  have hInt19 : (890575351410627262178929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (549635248382332430559053865177085580066470429819413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (69927372067966157683440757528580206437202893184598839349340743167766249811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (24276328621254217983601 : Int) * (80221181917497837948895645649411990088401387767055 : Int) * (69927372067966157683440757528580206437202893184598839349340743167766249811 : Int) = (278210824944942013030507228703391390789341350611008939416689404285437865 : Int) * 890575351410627262178929 * 549635248382332430559053865177085580066470429819413 := rfl
  have hBridge23 : ((q11EdgeS002G038082E0LogY ^ 2) * q11EdgeS002G038082E0LogH3) = N3.frac (278210824944942013030507228703391390789341350611008939416689404285437865) (69927372067966157683440757528580206437202893184598839349340743167766249811) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (69927372067966157683440757528580206437202893184598839349340743167766249811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (349636860339830788417203787642901032186014465922994196746703715838831249055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 69927372067966157683440757528580206437202893184598839349340743167766249811 + (278210824944942013030507228703391390789341350611008939416689404285437865 : Int) * 5) * (349636860339830788417203787642901032186014465922994196746703715838831249055 : Int) = (71318426192690867748593293672097163391149599937653884046424190189193439136 : Int) * 5 * 69927372067966157683440757528580206437202893184598839349340743167766249811 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G038082E0LogY ^ 2) * q11EdgeS002G038082E0LogH3)) = N3.frac (71318426192690867748593293672097163391149599937653884046424190189193439136) (349636860339830788417203787642901032186014465922994196746703715838831249055) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (349636860339830788417203787642901032186014465922994196746703715838831249055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (349636860339830788417203787642901032186014465922994196746703715838831249055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (71318426192690867748593293672097163391149599937653884046424190189193439136 : Int) * 349636860339830788417203787642901032186014465922994196746703715838831249055 = (71318426192690867748593293672097163391149599937653884046424190189193439136 : Int) * 349636860339830788417203787642901032186014465922994196746703715838831249055 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G038082E0LogY ^ 2) * q11EdgeS002G038082E0LogH3)) = q11EdgeS002G038082E0LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G038082E0LogY ^ 2) 2 3 q11EdgeS002G038082E0LogH3 q11EdgeS002G038082E0LogH2 q11EdgeS002G038082E0LogH3_exact hBridge32
theorem q11EdgeS002G038082E0LogH1_exact : hsum (q11EdgeS002G038082E0LogY ^ 2) 1 5 = q11EdgeS002G038082E0LogH1 := by
  have hBridge1 : q11EdgeS002G038082E0LogY = N3.frac (-155808628199) (943702999577) := rfl
  have hInt2 : (943702999577 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (943702999577 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (890575351410627262178929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-155808628199 : Int) * (-155808628199 : Int) * (890575351410627262178929 : Int) = (24276328621254217983601 : Int) * 943702999577 * 943702999577 := rfl
  have hBridge6 : (q11EdgeS002G038082E0LogY * q11EdgeS002G038082E0LogY) = N3.frac (24276328621254217983601) (890575351410627262178929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G038082E0LogY ^ 2) = (q11EdgeS002G038082E0LogY * q11EdgeS002G038082E0LogY) := pow_two q11EdgeS002G038082E0LogY
  have hBridge8 : (q11EdgeS002G038082E0LogY ^ 2) = N3.frac (24276328621254217983601) (890575351410627262178929) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G038082E0LogH1 = N3.frac (105524006138755497931377229688013744091066320685853993141087348417145285927287338246194017096996101) (311377969763253210393439277593409337553857871383121729361021512051295082046741301555820973972162095) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G038082E0LogH2 = N3.frac (71318426192690867748593293672097163391149599937653884046424190189193439136) (349636860339830788417203787642901032186014465922994196746703715838831249055) := rfl
  have hInt19 : (890575351410627262178929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (349636860339830788417203787642901032186014465922994196746703715838831249055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (311377969763253210393439277593409337553857871383121729361021512051295082046741301555820973972162095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (24276328621254217983601 : Int) * (71318426192690867748593293672097163391149599937653884046424190189193439136 : Int) * (311377969763253210393439277593409337553857871383121729361021512051295082046741301555820973972162095 : Int) = (1731349551004427800230803823543964906447030224813416687413511066713591911706904394253692439608736 : Int) * 890575351410627262178929 * 349636860339830788417203787642901032186014465922994196746703715838831249055 := rfl
  have hBridge23 : ((q11EdgeS002G038082E0LogY ^ 2) * q11EdgeS002G038082E0LogH2) = N3.frac (1731349551004427800230803823543964906447030224813416687413511066713591911706904394253692439608736) (311377969763253210393439277593409337553857871383121729361021512051295082046741301555820973972162095) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (311377969763253210393439277593409337553857871383121729361021512051295082046741301555820973972162095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (311377969763253210393439277593409337553857871383121729361021512051295082046741301555820973972162095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 311377969763253210393439277593409337553857871383121729361021512051295082046741301555820973972162095 + (1731349551004427800230803823543964906447030224813416687413511066713591911706904394253692439608736 : Int) * 3) * (311377969763253210393439277593409337553857871383121729361021512051295082046741301555820973972162095 : Int) = (105524006138755497931377229688013744091066320685853993141087348417145285927287338246194017096996101 : Int) * 3 * 311377969763253210393439277593409337553857871383121729361021512051295082046741301555820973972162095 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G038082E0LogY ^ 2) * q11EdgeS002G038082E0LogH2)) = N3.frac (105524006138755497931377229688013744091066320685853993141087348417145285927287338246194017096996101) (311377969763253210393439277593409337553857871383121729361021512051295082046741301555820973972162095) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (311377969763253210393439277593409337553857871383121729361021512051295082046741301555820973972162095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (311377969763253210393439277593409337553857871383121729361021512051295082046741301555820973972162095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (105524006138755497931377229688013744091066320685853993141087348417145285927287338246194017096996101 : Int) * 311377969763253210393439277593409337553857871383121729361021512051295082046741301555820973972162095 = (105524006138755497931377229688013744091066320685853993141087348417145285927287338246194017096996101 : Int) * 311377969763253210393439277593409337553857871383121729361021512051295082046741301555820973972162095 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G038082E0LogY ^ 2) * q11EdgeS002G038082E0LogH2)) = q11EdgeS002G038082E0LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G038082E0LogY ^ 2) 1 4 q11EdgeS002G038082E0LogH2 q11EdgeS002G038082E0LogH1 q11EdgeS002G038082E0LogH2_exact hBridge32
theorem q11EdgeS002G038082E0LogH0_exact : hsum (q11EdgeS002G038082E0LogY ^ 2) 0 6 = q11EdgeS002G038082E0LogH0 := by
  have hBridge1 : q11EdgeS002G038082E0LogY = N3.frac (-155808628199) (943702999577) := rfl
  have hInt2 : (943702999577 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (943702999577 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (890575351410627262178929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-155808628199 : Int) * (-155808628199 : Int) * (890575351410627262178929 : Int) = (24276328621254217983601 : Int) * 943702999577 * 943702999577 := rfl
  have hBridge6 : (q11EdgeS002G038082E0LogY * q11EdgeS002G038082E0LogY) = N3.frac (24276328621254217983601) (890575351410627262178929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G038082E0LogY ^ 2) = (q11EdgeS002G038082E0LogY * q11EdgeS002G038082E0LogY) := pow_two q11EdgeS002G038082E0LogY
  have hBridge8 : (q11EdgeS002G038082E0LogY ^ 2) = N3.frac (24276328621254217983601) (890575351410627262178929) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G038082E0LogH0 = N3.frac (279867280293892573866546728791800489484951272476238831175873238947505873089803006811979109754348058704534756531329260435956) (277305544843436897974732035488274003082631777236622064223792402622564708627911954264017024404144603033964021341898881496255) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G038082E0LogH1 = N3.frac (105524006138755497931377229688013744091066320685853993141087348417145285927287338246194017096996101) (311377969763253210393439277593409337553857871383121729361021512051295082046741301555820973972162095) := rfl
  have hInt19 : (890575351410627262178929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (311377969763253210393439277593409337553857871383121729361021512051295082046741301555820973972162095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (277305544843436897974732035488274003082631777236622064223792402622564708627911954264017024404144603033964021341898881496255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (24276328621254217983601 : Int) * (105524006138755497931377229688013744091066320685853993141087348417145285927287338246194017096996101 : Int) * (277305544843436897974732035488274003082631777236622064223792402622564708627911954264017024404144603033964021341898881496255 : Int) = (2561735450455675891814693303526486402319495239616766952080836324941164461891052547962085350203455670570735189430378939701 : Int) * 890575351410627262178929 * 311377969763253210393439277593409337553857871383121729361021512051295082046741301555820973972162095 := rfl
  have hBridge23 : ((q11EdgeS002G038082E0LogY ^ 2) * q11EdgeS002G038082E0LogH1) = N3.frac (2561735450455675891814693303526486402319495239616766952080836324941164461891052547962085350203455670570735189430378939701) (277305544843436897974732035488274003082631777236622064223792402622564708627911954264017024404144603033964021341898881496255) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (277305544843436897974732035488274003082631777236622064223792402622564708627911954264017024404144603033964021341898881496255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (277305544843436897974732035488274003082631777236622064223792402622564708627911954264017024404144603033964021341898881496255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 277305544843436897974732035488274003082631777236622064223792402622564708627911954264017024404144603033964021341898881496255 + (2561735450455675891814693303526486402319495239616766952080836324941164461891052547962085350203455670570735189430378939701 : Int) * 1) * (277305544843436897974732035488274003082631777236622064223792402622564708627911954264017024404144603033964021341898881496255 : Int) = (279867280293892573866546728791800489484951272476238831175873238947505873089803006811979109754348058704534756531329260435956 : Int) * 1 * 277305544843436897974732035488274003082631777236622064223792402622564708627911954264017024404144603033964021341898881496255 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G038082E0LogY ^ 2) * q11EdgeS002G038082E0LogH1)) = N3.frac (279867280293892573866546728791800489484951272476238831175873238947505873089803006811979109754348058704534756531329260435956) (277305544843436897974732035488274003082631777236622064223792402622564708627911954264017024404144603033964021341898881496255) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (277305544843436897974732035488274003082631777236622064223792402622564708627911954264017024404144603033964021341898881496255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (277305544843436897974732035488274003082631777236622064223792402622564708627911954264017024404144603033964021341898881496255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (279867280293892573866546728791800489484951272476238831175873238947505873089803006811979109754348058704534756531329260435956 : Int) * 277305544843436897974732035488274003082631777236622064223792402622564708627911954264017024404144603033964021341898881496255 = (279867280293892573866546728791800489484951272476238831175873238947505873089803006811979109754348058704534756531329260435956 : Int) * 277305544843436897974732035488274003082631777236622064223792402622564708627911954264017024404144603033964021341898881496255 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G038082E0LogY ^ 2) * q11EdgeS002G038082E0LogH1)) = q11EdgeS002G038082E0LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G038082E0LogY ^ 2) 0 5 q11EdgeS002G038082E0LogH1 q11EdgeS002G038082E0LogH0 q11EdgeS002G038082E0LogH1_exact hBridge32
theorem q11EdgeS002G038082E0LogP0_exact : (q11EdgeS002G038082E0LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G038082E0LogP0 := by
  have hBridge1 : q11EdgeS002G038082E0LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G038082E0LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G038082E0LogP1_exact : (q11EdgeS002G038082E0LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G038082E0LogP1 := by
  have hBridge1 : q11EdgeS002G038082E0LogP1 = N3.frac (24276328621254217983601) (890575351410627262178929) := rfl
  have hBridge2 : q11EdgeS002G038082E0LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G038082E0LogY = N3.frac (-155808628199) (943702999577) := rfl
  have hInt4 : (943702999577 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (943702999577 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (890575351410627262178929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-155808628199 : Int) * (-155808628199 : Int) * (890575351410627262178929 : Int) = (24276328621254217983601 : Int) * 943702999577 * 943702999577 := rfl
  have hBridge8 : (q11EdgeS002G038082E0LogY * q11EdgeS002G038082E0LogY) = N3.frac (24276328621254217983601) (890575351410627262178929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G038082E0LogY ^ 2) = (q11EdgeS002G038082E0LogY * q11EdgeS002G038082E0LogY) := pow_two q11EdgeS002G038082E0LogY
  have hBridge10 : (q11EdgeS002G038082E0LogY ^ 2) = N3.frac (24276328621254217983601) (890575351410627262178929) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (890575351410627262178929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (890575351410627262178929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (24276328621254217983601 : Int) * (890575351410627262178929 : Int) = (24276328621254217983601 : Int) * 1 * 890575351410627262178929 := rfl
  have hBridge15 : (q11EdgeS002G038082E0LogP0 * (q11EdgeS002G038082E0LogY ^ 2)) = N3.frac (24276328621254217983601) (890575351410627262178929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (890575351410627262178929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (890575351410627262178929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (24276328621254217983601 : Int) * 890575351410627262178929 = (24276328621254217983601 : Int) * 890575351410627262178929 := rfl
  have hBridge19 : (q11EdgeS002G038082E0LogP0 * (q11EdgeS002G038082E0LogY ^ 2)) = q11EdgeS002G038082E0LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G038082E0LogY ^ 2) 0 q11EdgeS002G038082E0LogP0 q11EdgeS002G038082E0LogP1 q11EdgeS002G038082E0LogP0_exact hBridge19
theorem q11EdgeS002G038082E0LogP2_exact : (q11EdgeS002G038082E0LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G038082E0LogP2 := by
  have hBridge1 : q11EdgeS002G038082E0LogP2 = N3.frac (589340131327126720263596356671628158304927201) (793124456540162237458952186402720894756811587041) := rfl
  have hBridge2 : q11EdgeS002G038082E0LogP1 = N3.frac (24276328621254217983601) (890575351410627262178929) := rfl
  have hBridge3 : q11EdgeS002G038082E0LogY = N3.frac (-155808628199) (943702999577) := rfl
  have hInt4 : (943702999577 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (943702999577 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (890575351410627262178929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-155808628199 : Int) * (-155808628199 : Int) * (890575351410627262178929 : Int) = (24276328621254217983601 : Int) * 943702999577 * 943702999577 := rfl
  have hBridge8 : (q11EdgeS002G038082E0LogY * q11EdgeS002G038082E0LogY) = N3.frac (24276328621254217983601) (890575351410627262178929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G038082E0LogY ^ 2) = (q11EdgeS002G038082E0LogY * q11EdgeS002G038082E0LogY) := pow_two q11EdgeS002G038082E0LogY
  have hBridge10 : (q11EdgeS002G038082E0LogY ^ 2) = N3.frac (24276328621254217983601) (890575351410627262178929) := hBridge9.trans hBridge8
  have hInt11 : (890575351410627262178929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (890575351410627262178929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (793124456540162237458952186402720894756811587041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (24276328621254217983601 : Int) * (24276328621254217983601 : Int) * (793124456540162237458952186402720894756811587041 : Int) = (589340131327126720263596356671628158304927201 : Int) * 890575351410627262178929 * 890575351410627262178929 := rfl
  have hBridge15 : (q11EdgeS002G038082E0LogP1 * (q11EdgeS002G038082E0LogY ^ 2)) = N3.frac (589340131327126720263596356671628158304927201) (793124456540162237458952186402720894756811587041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (793124456540162237458952186402720894756811587041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (793124456540162237458952186402720894756811587041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (589340131327126720263596356671628158304927201 : Int) * 793124456540162237458952186402720894756811587041 = (589340131327126720263596356671628158304927201 : Int) * 793124456540162237458952186402720894756811587041 := rfl
  have hBridge19 : (q11EdgeS002G038082E0LogP1 * (q11EdgeS002G038082E0LogY ^ 2)) = q11EdgeS002G038082E0LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G038082E0LogY ^ 2) 1 q11EdgeS002G038082E0LogP1 q11EdgeS002G038082E0LogP2 q11EdgeS002G038082E0LogP1_exact hBridge19
theorem q11EdgeS002G038082E0LogP3_exact : (q11EdgeS002G038082E0LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G038082E0LogP3 := by
  have hBridge1 : q11EdgeS002G038082E0LogP3 = N3.frac (14307014697790445972670135584797190811125054369047651636141316830801) (706337091595617754378189469985658650880837304894937771205462052199659089) := rfl
  have hBridge2 : q11EdgeS002G038082E0LogP2 = N3.frac (589340131327126720263596356671628158304927201) (793124456540162237458952186402720894756811587041) := rfl
  have hBridge3 : q11EdgeS002G038082E0LogY = N3.frac (-155808628199) (943702999577) := rfl
  have hInt4 : (943702999577 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (943702999577 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (890575351410627262178929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-155808628199 : Int) * (-155808628199 : Int) * (890575351410627262178929 : Int) = (24276328621254217983601 : Int) * 943702999577 * 943702999577 := rfl
  have hBridge8 : (q11EdgeS002G038082E0LogY * q11EdgeS002G038082E0LogY) = N3.frac (24276328621254217983601) (890575351410627262178929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G038082E0LogY ^ 2) = (q11EdgeS002G038082E0LogY * q11EdgeS002G038082E0LogY) := pow_two q11EdgeS002G038082E0LogY
  have hBridge10 : (q11EdgeS002G038082E0LogY ^ 2) = N3.frac (24276328621254217983601) (890575351410627262178929) := hBridge9.trans hBridge8
  have hInt11 : (793124456540162237458952186402720894756811587041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (890575351410627262178929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (706337091595617754378189469985658650880837304894937771205462052199659089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (589340131327126720263596356671628158304927201 : Int) * (24276328621254217983601 : Int) * (706337091595617754378189469985658650880837304894937771205462052199659089 : Int) = (14307014697790445972670135584797190811125054369047651636141316830801 : Int) * 793124456540162237458952186402720894756811587041 * 890575351410627262178929 := rfl
  have hBridge15 : (q11EdgeS002G038082E0LogP2 * (q11EdgeS002G038082E0LogY ^ 2)) = N3.frac (14307014697790445972670135584797190811125054369047651636141316830801) (706337091595617754378189469985658650880837304894937771205462052199659089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (706337091595617754378189469985658650880837304894937771205462052199659089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (706337091595617754378189469985658650880837304894937771205462052199659089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (14307014697790445972670135584797190811125054369047651636141316830801 : Int) * 706337091595617754378189469985658650880837304894937771205462052199659089 = (14307014697790445972670135584797190811125054369047651636141316830801 : Int) * 706337091595617754378189469985658650880837304894937771205462052199659089 := rfl
  have hBridge19 : (q11EdgeS002G038082E0LogP2 * (q11EdgeS002G038082E0LogY ^ 2)) = q11EdgeS002G038082E0LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G038082E0LogY ^ 2) 2 q11EdgeS002G038082E0LogP2 q11EdgeS002G038082E0LogP3 q11EdgeS002G038082E0LogP2_exact hBridge19
theorem q11EdgeS002G038082E0LogP4_exact : (q11EdgeS002G038082E0LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G038082E0LogP4 := by
  have hBridge1 : q11EdgeS002G038082E0LogP4 = N3.frac (347321790392674969454508353854377348790791781388026058887245717085827464756432113909694401) (629046403562127697764523793117998661724965396733579251234386893032919357670184447587517119135681) := rfl
  have hBridge2 : q11EdgeS002G038082E0LogP3 = N3.frac (14307014697790445972670135584797190811125054369047651636141316830801) (706337091595617754378189469985658650880837304894937771205462052199659089) := rfl
  have hBridge3 : q11EdgeS002G038082E0LogY = N3.frac (-155808628199) (943702999577) := rfl
  have hInt4 : (943702999577 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (943702999577 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (890575351410627262178929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-155808628199 : Int) * (-155808628199 : Int) * (890575351410627262178929 : Int) = (24276328621254217983601 : Int) * 943702999577 * 943702999577 := rfl
  have hBridge8 : (q11EdgeS002G038082E0LogY * q11EdgeS002G038082E0LogY) = N3.frac (24276328621254217983601) (890575351410627262178929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G038082E0LogY ^ 2) = (q11EdgeS002G038082E0LogY * q11EdgeS002G038082E0LogY) := pow_two q11EdgeS002G038082E0LogY
  have hBridge10 : (q11EdgeS002G038082E0LogY ^ 2) = N3.frac (24276328621254217983601) (890575351410627262178929) := hBridge9.trans hBridge8
  have hInt11 : (706337091595617754378189469985658650880837304894937771205462052199659089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (890575351410627262178929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (629046403562127697764523793117998661724965396733579251234386893032919357670184447587517119135681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (14307014697790445972670135584797190811125054369047651636141316830801 : Int) * (24276328621254217983601 : Int) * (629046403562127697764523793117998661724965396733579251234386893032919357670184447587517119135681 : Int) = (347321790392674969454508353854377348790791781388026058887245717085827464756432113909694401 : Int) * 706337091595617754378189469985658650880837304894937771205462052199659089 * 890575351410627262178929 := rfl
  have hBridge15 : (q11EdgeS002G038082E0LogP3 * (q11EdgeS002G038082E0LogY ^ 2)) = N3.frac (347321790392674969454508353854377348790791781388026058887245717085827464756432113909694401) (629046403562127697764523793117998661724965396733579251234386893032919357670184447587517119135681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (629046403562127697764523793117998661724965396733579251234386893032919357670184447587517119135681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (629046403562127697764523793117998661724965396733579251234386893032919357670184447587517119135681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (347321790392674969454508353854377348790791781388026058887245717085827464756432113909694401 : Int) * 629046403562127697764523793117998661724965396733579251234386893032919357670184447587517119135681 = (347321790392674969454508353854377348790791781388026058887245717085827464756432113909694401 : Int) * 629046403562127697764523793117998661724965396733579251234386893032919357670184447587517119135681 := rfl
  have hBridge19 : (q11EdgeS002G038082E0LogP3 * (q11EdgeS002G038082E0LogY ^ 2)) = q11EdgeS002G038082E0LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G038082E0LogY ^ 2) 3 q11EdgeS002G038082E0LogP3 q11EdgeS002G038082E0LogP4 q11EdgeS002G038082E0LogP3_exact hBridge19
theorem q11EdgeS002G038082E0LogP5_exact : (q11EdgeS002G038082E0LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G038082E0LogP5 := by
  have hBridge1 : q11EdgeS002G038082E0LogP5 = N3.frac (8431697920894953634933096912893925879199667869758675482318981399206300488148624092694412460952915476228339518001) (560213221905933127221680879774290915318448034821458715603621015399120623490731220735387928089181016230230346145250265649) := rfl
  have hBridge2 : q11EdgeS002G038082E0LogP4 = N3.frac (347321790392674969454508353854377348790791781388026058887245717085827464756432113909694401) (629046403562127697764523793117998661724965396733579251234386893032919357670184447587517119135681) := rfl
  have hBridge3 : q11EdgeS002G038082E0LogY = N3.frac (-155808628199) (943702999577) := rfl
  have hInt4 : (943702999577 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (943702999577 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (890575351410627262178929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-155808628199 : Int) * (-155808628199 : Int) * (890575351410627262178929 : Int) = (24276328621254217983601 : Int) * 943702999577 * 943702999577 := rfl
  have hBridge8 : (q11EdgeS002G038082E0LogY * q11EdgeS002G038082E0LogY) = N3.frac (24276328621254217983601) (890575351410627262178929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G038082E0LogY ^ 2) = (q11EdgeS002G038082E0LogY * q11EdgeS002G038082E0LogY) := pow_two q11EdgeS002G038082E0LogY
  have hBridge10 : (q11EdgeS002G038082E0LogY ^ 2) = N3.frac (24276328621254217983601) (890575351410627262178929) := hBridge9.trans hBridge8
  have hInt11 : (629046403562127697764523793117998661724965396733579251234386893032919357670184447587517119135681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (890575351410627262178929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (560213221905933127221680879774290915318448034821458715603621015399120623490731220735387928089181016230230346145250265649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (347321790392674969454508353854377348790791781388026058887245717085827464756432113909694401 : Int) * (24276328621254217983601 : Int) * (560213221905933127221680879774290915318448034821458715603621015399120623490731220735387928089181016230230346145250265649 : Int) = (8431697920894953634933096912893925879199667869758675482318981399206300488148624092694412460952915476228339518001 : Int) * 629046403562127697764523793117998661724965396733579251234386893032919357670184447587517119135681 * 890575351410627262178929 := rfl
  have hBridge15 : (q11EdgeS002G038082E0LogP4 * (q11EdgeS002G038082E0LogY ^ 2)) = N3.frac (8431697920894953634933096912893925879199667869758675482318981399206300488148624092694412460952915476228339518001) (560213221905933127221680879774290915318448034821458715603621015399120623490731220735387928089181016230230346145250265649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (560213221905933127221680879774290915318448034821458715603621015399120623490731220735387928089181016230230346145250265649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (560213221905933127221680879774290915318448034821458715603621015399120623490731220735387928089181016230230346145250265649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8431697920894953634933096912893925879199667869758675482318981399206300488148624092694412460952915476228339518001 : Int) * 560213221905933127221680879774290915318448034821458715603621015399120623490731220735387928089181016230230346145250265649 = (8431697920894953634933096912893925879199667869758675482318981399206300488148624092694412460952915476228339518001 : Int) * 560213221905933127221680879774290915318448034821458715603621015399120623490731220735387928089181016230230346145250265649 := rfl
  have hBridge19 : (q11EdgeS002G038082E0LogP4 * (q11EdgeS002G038082E0LogY ^ 2)) = q11EdgeS002G038082E0LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G038082E0LogY ^ 2) 4 q11EdgeS002G038082E0LogP4 q11EdgeS002G038082E0LogP5 q11EdgeS002G038082E0LogP4_exact hBridge19
theorem q11EdgeS002G038082E0LogP6_exact : (q11EdgeS002G038082E0LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G038082E0LogP6 := by
  have hBridge1 : q11EdgeS002G038082E0LogP6 = N3.frac (204690669562791846105976985125062634130001697454927524647990225160710186802763165695159567447057608559858742091521976127539638462301601) (498912086963756105305646237483521127905954530072203091795734802316968615719837845649157679768248160845849606431223871033196674292645007820309921) := rfl
  have hBridge2 : q11EdgeS002G038082E0LogP5 = N3.frac (8431697920894953634933096912893925879199667869758675482318981399206300488148624092694412460952915476228339518001) (560213221905933127221680879774290915318448034821458715603621015399120623490731220735387928089181016230230346145250265649) := rfl
  have hBridge3 : q11EdgeS002G038082E0LogY = N3.frac (-155808628199) (943702999577) := rfl
  have hInt4 : (943702999577 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (943702999577 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (890575351410627262178929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-155808628199 : Int) * (-155808628199 : Int) * (890575351410627262178929 : Int) = (24276328621254217983601 : Int) * 943702999577 * 943702999577 := rfl
  have hBridge8 : (q11EdgeS002G038082E0LogY * q11EdgeS002G038082E0LogY) = N3.frac (24276328621254217983601) (890575351410627262178929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G038082E0LogY ^ 2) = (q11EdgeS002G038082E0LogY * q11EdgeS002G038082E0LogY) := pow_two q11EdgeS002G038082E0LogY
  have hBridge10 : (q11EdgeS002G038082E0LogY ^ 2) = N3.frac (24276328621254217983601) (890575351410627262178929) := hBridge9.trans hBridge8
  have hInt11 : (560213221905933127221680879774290915318448034821458715603621015399120623490731220735387928089181016230230346145250265649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (890575351410627262178929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (498912086963756105305646237483521127905954530072203091795734802316968615719837845649157679768248160845849606431223871033196674292645007820309921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (8431697920894953634933096912893925879199667869758675482318981399206300488148624092694412460952915476228339518001 : Int) * (24276328621254217983601 : Int) * (498912086963756105305646237483521127905954530072203091795734802316968615719837845649157679768248160845849606431223871033196674292645007820309921 : Int) = (204690669562791846105976985125062634130001697454927524647990225160710186802763165695159567447057608559858742091521976127539638462301601 : Int) * 560213221905933127221680879774290915318448034821458715603621015399120623490731220735387928089181016230230346145250265649 * 890575351410627262178929 := rfl
  have hBridge15 : (q11EdgeS002G038082E0LogP5 * (q11EdgeS002G038082E0LogY ^ 2)) = N3.frac (204690669562791846105976985125062634130001697454927524647990225160710186802763165695159567447057608559858742091521976127539638462301601) (498912086963756105305646237483521127905954530072203091795734802316968615719837845649157679768248160845849606431223871033196674292645007820309921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (498912086963756105305646237483521127905954530072203091795734802316968615719837845649157679768248160845849606431223871033196674292645007820309921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (498912086963756105305646237483521127905954530072203091795734802316968615719837845649157679768248160845849606431223871033196674292645007820309921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (204690669562791846105976985125062634130001697454927524647990225160710186802763165695159567447057608559858742091521976127539638462301601 : Int) * 498912086963756105305646237483521127905954530072203091795734802316968615719837845649157679768248160845849606431223871033196674292645007820309921 = (204690669562791846105976985125062634130001697454927524647990225160710186802763165695159567447057608559858742091521976127539638462301601 : Int) * 498912086963756105305646237483521127905954530072203091795734802316968615719837845649157679768248160845849606431223871033196674292645007820309921 := rfl
  have hBridge19 : (q11EdgeS002G038082E0LogP5 * (q11EdgeS002G038082E0LogY ^ 2)) = q11EdgeS002G038082E0LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G038082E0LogY ^ 2) 5 q11EdgeS002G038082E0LogP5 q11EdgeS002G038082E0LogP6 q11EdgeS002G038082E0LogP5_exact hBridge19
def q11EdgeS002G038082E0LogPositive : QI := ⟨((1919949821691 : Rat) / 1099511627776), ((1919949821999 : Rat) / 1099511627776)⟩
theorem q11EdgeS002G038082E0LogPositive_exact : logPos q11EdgeS002G038082E0LogArgument q11EdgeS002G038082E0LogK = q11EdgeS002G038082E0LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G038082E0LogArgument q11EdgeS002G038082E0LogK q11EdgeS002G038082E0LogDown q11EdgeS002G038082E0LogUp q11EdgeS002G038082E0LogY q11EdgeS002G038082E0LogH0 q11EdgeS002G038082E0LogP6 q11EdgeS002G038082E0LogPositive
    q11EdgeS002G038082E0LogDown_exact q11EdgeS002G038082E0LogUp_exact q11EdgeS002G038082E0LogY_exact q11EdgeS002G038082E0LogH0_exact q11EdgeS002G038082E0LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G038082E0LogDown = N3.frac (393947185689) (549755813888) := rfl
  have hBridge5 : q11EdgeS002G038082E0LogUp = N3.frac (787894371379) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G038082E0LogY = N3.frac (-155808628199) (943702999577) := rfl
  have hBridge7 : q11EdgeS002G038082E0LogH0 = N3.frac (279867280293892573866546728791800489484951272476238831175873238947505873089803006811979109754348058704534756531329260435956) (277305544843436897974732035488274003082631777236622064223792402622564708627911954264017024404144603033964021341898881496255) := rfl
  have hBridge8 : q11EdgeS002G038082E0LogP6 = N3.frac (204690669562791846105976985125062634130001697454927524647990225160710186802763165695159567447057608559858742091521976127539638462301601) (498912086963756105305646237483521127905954530072203091795734802316968615719837845649157679768248160845849606431223871033196674292645007820309921) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (393947185689 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 393947185688 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G038082E0LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (943702999577 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 943702999576 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-155808628199 : Int) * 1 < (0 : Int) * 943702999577 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 155808628198 rfl
  have hBridge16 : q11EdgeS002G038082E0LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS002G038082E0LogY) = N3.frac (155808628199) (943702999577) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-155808628199) (943702999577))
  have hInt18 : (943702999577 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (277305544843436897974732035488274003082631777236622064223792402622564708627911954264017024404144603033964021341898881496255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (261694074468085685460674738243078990519548952769578710103094428565457996916941523225208901327585272994007781749047219137037105392084135 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-155808628199 : Int) * (279867280293892573866546728791800489484951272476238831175873238947505873089803006811979109754348058704534756531329260435956 : Int) * (261694074468085685460674738243078990519548952769578710103094428565457996916941523225208901327585272994007781749047219137037105392084135 : Int) = (-43605737020376427492019923110381330945946981818882238108607963466325828658617996026519917411070230902332281475662867634515509055123244 : Int) * 943702999577 * 277305544843436897974732035488274003082631777236622064223792402622564708627911954264017024404144603033964021341898881496255 := rfl
  have hBridge22 : (q11EdgeS002G038082E0LogY * q11EdgeS002G038082E0LogH0) = N3.frac (-43605737020376427492019923110381330945946981818882238108607963466325828658617996026519917411070230902332281475662867634515509055123244) (261694074468085685460674738243078990519548952769578710103094428565457996916941523225208901327585272994007781749047219137037105392084135) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (261694074468085685460674738243078990519548952769578710103094428565457996916941523225208901327585272994007781749047219137037105392084135 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (261694074468085685460674738243078990519548952769578710103094428565457996916941523225208901327585272994007781749047219137037105392084135 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-43605737020376427492019923110381330945946981818882238108607963466325828658617996026519917411070230902332281475662867634515509055123244 : Int) * (261694074468085685460674738243078990519548952769578710103094428565457996916941523225208901327585272994007781749047219137037105392084135 : Int) = (-87211474040752854984039846220762661891893963637764476217215926932651657317235992053039834822140461804664562951325735269031018110246488 : Int) * 1 * 261694074468085685460674738243078990519548952769578710103094428565457996916941523225208901327585272994007781749047219137037105392084135 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS002G038082E0LogY * q11EdgeS002G038082E0LogH0)) = N3.frac (-87211474040752854984039846220762661891893963637764476217215926932651657317235992053039834822140461804664562951325735269031018110246488) (261694074468085685460674738243078990519548952769578710103094428565457996916941523225208901327585272994007781749047219137037105392084135) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (943702999577 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (498912086963756105305646237483521127905954530072203091795734802316968615719837845649157679768248160845849606431223871033196674292645007820309921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (470824832992917715059585438707622980512703570788509508116368412321334412180580410003155641160741395592741839100170877245233103672949778589261095069471903417 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (155808628199 : Int) * (204690669562791846105976985125062634130001697454927524647990225160710186802763165695159567447057608559858742091521976127539638462301601 : Int) * (470824832992917715059585438707622980512703570788509508116368412321334412180580410003155641160741395592741839100170877245233103672949778589261095069471903417 : Int) = (31892572429713400634354994027001837477749002309993687248370117344651388518343562629649348418336262548637110582497779208493577333807630228011446599 : Int) * 943702999577 * 498912086963756105305646237483521127905954530072203091795734802316968615719837845649157679768248160845849606431223871033196674292645007820309921 := rfl
  have hBridge32 : ((-q11EdgeS002G038082E0LogY) * q11EdgeS002G038082E0LogP6) = N3.frac (31892572429713400634354994027001837477749002309993687248370117344651388518343562629649348418336262548637110582497779208493577333807630228011446599) (470824832992917715059585438707622980512703570788509508116368412321334412180580410003155641160741395592741839100170877245233103672949778589261095069471903417) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (943702999577 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (943702999577 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (890575351410627262178929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-155808628199 : Int) * (-155808628199 : Int) * (890575351410627262178929 : Int) = (24276328621254217983601 : Int) * 943702999577 * 943702999577 := rfl
  have hBridge37 : (q11EdgeS002G038082E0LogY * q11EdgeS002G038082E0LogY) = N3.frac (24276328621254217983601) (890575351410627262178929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS002G038082E0LogY ^ 2) = (q11EdgeS002G038082E0LogY * q11EdgeS002G038082E0LogY) := pow_two q11EdgeS002G038082E0LogY
  have hBridge39 : (q11EdgeS002G038082E0LogY ^ 2) = N3.frac (24276328621254217983601) (890575351410627262178929) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (890575351410627262178929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (890575351410627262178929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 890575351410627262178929 - (24276328621254217983601 : Int) * 1) * (890575351410627262178929 : Int) = (866299022789373044195328 : Int) * 1 * 890575351410627262178929 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS002G038082E0LogY ^ 2)) = N3.frac (866299022789373044195328) (890575351410627262178929) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (470824832992917715059585438707622980512703570788509508116368412321334412180580410003155641160741395592741839100170877245233103672949778589261095069471903417 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (890575351410627262178929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (457990547437317268156633946995367533224924605284480523897513651471019391705856197221194508981522879680196334506978884873821268368261294820431153274913030144 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (866299022789373044195328 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (31892572429713400634354994027001837477749002309993687248370117344651388518343562629649348418336262548637110582497779208493577333807630228011446599 : Int) * 890575351410627262178929 * (457990547437317268156633946995367533224924605284480523897513651471019391705856197221194508981522879680196334506978884873821268368261294820431153274913030144 : Int) = (31892572429713400634354994027001837477749002309993687248370117344651388518343562629649348418336262548637110582497779208493577333807630228011446599 : Int) * 470824832992917715059585438707622980512703570788509508116368412321334412180580410003155641160741395592741839100170877245233103672949778589261095069471903417 * (866299022789373044195328 : Int) := rfl
  have hBridge50 : (((-q11EdgeS002G038082E0LogY) * q11EdgeS002G038082E0LogP6) / ((1 : Rat) - (q11EdgeS002G038082E0LogY ^ 2))) = N3.frac (31892572429713400634354994027001837477749002309993687248370117344651388518343562629649348418336262548637110582497779208493577333807630228011446599) (457990547437317268156633946995367533224924605284480523897513651471019391705856197221194508981522879680196334506978884873821268368261294820431153274913030144) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (457990547437317268156633946995367533224924605284480523897513651471019391705856197221194508981522879680196334506978884873821268368261294820431153274913030144 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (228995273718658634078316973497683766612462302642240261948756825735509695852928098610597254490761439840098167253489442436910634184130647410215576637456515072 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (31892572429713400634354994027001837477749002309993687248370117344651388518343562629649348418336262548637110582497779208493577333807630228011446599 : Int) * (228995273718658634078316973497683766612462302642240261948756825735509695852928098610597254490761439840098167253489442436910634184130647410215576637456515072 : Int) = (31892572429713400634354994027001837477749002309993687248370117344651388518343562629649348418336262548637110582497779208493577333807630228011446599 : Int) * 1 * 457990547437317268156633946995367533224924605284480523897513651471019391705856197221194508981522879680196334506978884873821268368261294820431153274913030144 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS002G038082E0LogY) * q11EdgeS002G038082E0LogP6) / ((1 : Rat) - (q11EdgeS002G038082E0LogY ^ 2)))) = N3.frac (31892572429713400634354994027001837477749002309993687248370117344651388518343562629649348418336262548637110582497779208493577333807630228011446599) (228995273718658634078316973497683766612462302642240261948756825735509695852928098610597254490761439840098167253489442436910634184130647410215576637456515072) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge61 : (q11EdgeS002G038082E0LogK : Rat) = (3 : Rat) := by simp only [q11EdgeS002G038082E0LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS002G038082E0LogK : Rat) = N3.frac (3) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (3 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS002G038082E0LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((787894371379 : Int) * 549755813888 - (393947185689 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge71 : (q11EdgeS002G038082E0LogUp - q11EdgeS002G038082E0LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (787894371378 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (393947185689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 549755813888 * (787894371378 : Int) = (1 : Int) * 1099511627776 * (393947185689 : Int) := rfl
  have hBridge77 : ((q11EdgeS002G038082E0LogUp - q11EdgeS002G038082E0LogDown) / q11EdgeS002G038082E0LogDown) = N3.frac (1) (787894371378) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (261694074468085685460674738243078990519548952769578710103094428565457996916941523225208901327585272994007781749047219137037105392084135 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (228995273718658634078316973497683766612462302642240261948756825735509695852928098610597254490761439840098167253489442436910634184130647410215576637456515072 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (12594740054526224874307433542372607163685426645323214407181625415453033271911045423582848996991879191205399198941919334030084880127185607561856715060108328960 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-87211474040752854984039846220762661891893963637764476217215926932651657317235992053039834822140461804664562951325735269031018110246488 : Int) * 228995273718658634078316973497683766612462302642240261948756825735509695852928098610597254490761439840098167253489442436910634184130647410215576637456515072 - (31892572429713400634354994027001837477749002309993687248370117344651388518343562629649348418336262548637110582497779208493577333807630228011446599 : Int) * 261694074468085685460674738243078990519548952769578710103094428565457996916941523225208901327585272994007781749047219137037105392084135) * (12594740054526224874307433542372607163685426645323214407181625415453033271911045423582848996991879191205399198941919334030084880127185607561856715060108328960 : Int) = (-4197289709394367770783817500553489592483004612879261473566527195364033768359485144220041092807978703594919201799694951270245473888288289363221025224390563393 : Int) * 261694074468085685460674738243078990519548952769578710103094428565457996916941523225208901327585272994007781749047219137037105392084135 * 228995273718658634078316973497683766612462302642240261948756825735509695852928098610597254490761439840098167253489442436910634184130647410215576637456515072 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS002G038082E0LogY * q11EdgeS002G038082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS002G038082E0LogY) * q11EdgeS002G038082E0LogP6) / ((1 : Rat) - (q11EdgeS002G038082E0LogY ^ 2))))) = N3.frac (-4197289709394367770783817500553489592483004612879261473566527195364033768359485144220041092807978703594919201799694951270245473888288289363221025224390563393) (12594740054526224874307433542372607163685426645323214407181625415453033271911045423582848996991879191205399198941919334030084880127185607561856715060108328960) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (3 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (2079441541679835928251 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS002G038082E0LogK : Rat) * L2.lo) = N3.frac (2079441541679835928251) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (12594740054526224874307433542372607163685426645323214407181625415453033271911045423582848996991879191205399198941919334030084880127185607561856715060108328960 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (1201128011181471335821860651242504803055327095539399567335283795876792266074280302389416598986804885025539321798507626917847145092695770984826728349696000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-4197289709394367770783817500553489592483004612879261473566527195364033768359485144220041092807978703594919201799694951270245473888288289363221025224390563393 : Int) * 1000000000000000000000 + (2079441541679835928251 : Int) * 12594740054526224874307433542372607163685426645323214407181625415453033271911045423582848996991879191205399198941919334030084880127185607561856715060108328960) * (1201128011181471335821860651242504803055327095539399567335283795876792266074280302389416598986804885025539321798507626917847145092695770984826728349696000000000000000000000 : Int) = (2097390743889467821388955102348370869368270181823077989383784278855877299001024013559275571528281265289707970870039848155847503384599048009854588090742232569738739437021071 : Int) * 12594740054526224874307433542372607163685426645323214407181625415453033271911045423582848996991879191205399198941919334030084880127185607561856715060108328960 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS002G038082E0LogY * q11EdgeS002G038082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS002G038082E0LogY) * q11EdgeS002G038082E0LogP6) / ((1 : Rat) - (q11EdgeS002G038082E0LogY ^ 2))))) + ((q11EdgeS002G038082E0LogK : Rat) * L2.lo)) = N3.frac (2097390743889467821388955102348370869368270181823077989383784278855877299001024013559275571528281265289707970870039848155847503384599048009854588090742232569738739437021071) (1201128011181471335821860651242504803055327095539399567335283795876792266074280302389416598986804885025539321798507626917847145092695770984826728349696000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (261694074468085685460674738243078990519548952769578710103094428565457996916941523225208901327585272994007781749047219137037105392084135 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (228995273718658634078316973497683766612462302642240261948756825735509695852928098610597254490761439840098167253489442436910634184130647410215576637456515072 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (12594740054526224874307433542372607163685426645323214407181625415453033271911045423582848996991879191205399198941919334030084880127185607561856715060108328960 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-87211474040752854984039846220762661891893963637764476217215926932651657317235992053039834822140461804664562951325735269031018110246488 : Int) * 228995273718658634078316973497683766612462302642240261948756825735509695852928098610597254490761439840098167253489442436910634184130647410215576637456515072 + (31892572429713400634354994027001837477749002309993687248370117344651388518343562629649348418336262548637110582497779208493577333807630228011446599 : Int) * 261694074468085685460674738243078990519548952769578710103094428565457996916941523225208901327585272994007781749047219137037105392084135) * (12594740054526224874307433542372607163685426645323214407181625415453033271911045423582848996991879191205399198941919334030084880127185607561856715060108328960 : Int) = (-4197289705886184803515343430774440249512802490326871219467221598043320860447832407202249203546550377577930321449612787195489760953994782644381700143131437503 : Int) * 261694074468085685460674738243078990519548952769578710103094428565457996916941523225208901327585272994007781749047219137037105392084135 * 228995273718658634078316973497683766612462302642240261948756825735509695852928098610597254490761439840098167253489442436910634184130647410215576637456515072 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS002G038082E0LogY * q11EdgeS002G038082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS002G038082E0LogY) * q11EdgeS002G038082E0LogP6) / ((1 : Rat) - (q11EdgeS002G038082E0LogY ^ 2))))) = N3.frac (-4197289705886184803515343430774440249512802490326871219467221598043320860447832407202249203546550377577930321449612787195489760953994782644381700143131437503) (12594740054526224874307433542372607163685426645323214407181625415453033271911045423582848996991879191205399198941919334030084880127185607561856715060108328960) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (12594740054526224874307433542372607163685426645323214407181625415453033271911045423582848996991879191205399198941919334030084880127185607561856715060108328960 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (787894371378 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (4198246684842074958102477847457535721228475548441071469060541805151011090637015141194282998997293063735133066313973111343361626709061869187285571686702776320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-4197289705886184803515343430774440249512802490326871219467221598043320860447832407202249203546550377577930321449612787195489760953994782644381700143131437503 : Int) * 787894371378 + (1 : Int) * 12594740054526224874307433542372607163685426645323214407181625415453033271911045423582848996991879191205399198941919334030084880127185607561856715060108328960) * (4198246684842074958102477847457535721228475548441071469060541805151011090637015141194282998997293063735133066313973111343361626709061869187285571686702776320 : Int) = (-1399096568623399829360711909269563208765731746789840477951870243218158661409895186201544127780836156441970517317998950746553886017064004478509424233284647061 : Int) * 12594740054526224874307433542372607163685426645323214407181625415453033271911045423582848996991879191205399198941919334030084880127185607561856715060108328960 * 787894371378 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS002G038082E0LogY * q11EdgeS002G038082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS002G038082E0LogY) * q11EdgeS002G038082E0LogP6) / ((1 : Rat) - (q11EdgeS002G038082E0LogY ^ 2))))) + ((q11EdgeS002G038082E0LogUp - q11EdgeS002G038082E0LogDown) / q11EdgeS002G038082E0LogDown)) = N3.frac (-1399096568623399829360711909269563208765731746789840477951870243218158661409895186201544127780836156441970517317998950746553886017064004478509424233284647061) (4198246684842074958102477847457535721228475548441071469060541805151011090637015141194282998997293063735133066313973111343361626709061869187285571686702776320) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (3 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (1039720770839917964127 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS002G038082E0LogK : Rat) * L2.hi) = N3.frac (1039720770839917964127) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (4198246684842074958102477847457535721228475548441071469060541805151011090637015141194282998997293063735133066313973111343361626709061869187285571686702776320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (400376003727157111940620217080834934351775698513133189111761265292264088691426767463138866328934961675179773932835875639282381697565256994942242783232000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-1399096568623399829360711909269563208765731746789840477951870243218158661409895186201544127780836156441970517317998950746553886017064004478509424233284647061 : Int) * 500000000000000000000 + (1039720770839917964127 : Int) * 4198246684842074958102477847457535721228475548441071469060541805151011090637015141194282998997293063735133066313973111343361626709061869187285571686702776320) * (400376003727157111940620217080834934351775698513133189111761265292264088691426767463138866328934961675179773932835875639282381697565256994942242783232000000000000000000000 : Int) = (699130248075186233061056640844625853474800250208855187707356853024207158855575625810021630166040863382465503993571687533151611662674438082046376952594103864769911911783803 : Int) * 4198246684842074958102477847457535721228475548441071469060541805151011090637015141194282998997293063735133066313973111343361626709061869187285571686702776320 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS002G038082E0LogY * q11EdgeS002G038082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS002G038082E0LogY) * q11EdgeS002G038082E0LogP6) / ((1 : Rat) - (q11EdgeS002G038082E0LogY ^ 2))))) + ((q11EdgeS002G038082E0LogUp - q11EdgeS002G038082E0LogDown) / q11EdgeS002G038082E0LogDown)) + ((q11EdgeS002G038082E0LogK : Rat) * L2.hi)) = N3.frac (699130248075186233061056640844625853474800250208855187707356853024207158855575625810021630166040863382465503993571687533151611662674438082046376952594103864769911911783803) (400376003727157111940620217080834934351775698513133189111761265292264088691426767463138866328934961675179773932835875639282381697565256994942242783232000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (1201128011181471335821860651242504803055327095539399567335283795876792266074280302389416598986804885025539321798507626917847145092695770984826728349696000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1919949821691 : Int) * 1201128011181471335821860651242504803055327095539399567335283795876792266074280302389416598986804885025539321798507626917847145092695770984826728349696000000000000000000000 ≤ (2097390743889467821388955102348370869368270181823077989383784278855877299001024013559275571528281265289707970870039848155847503384599048009854588090742232569738739437021071 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 292944263533515517941700574560675333104846579381227717134995674779876705709818644181563751659722402845716664995582052911517477587342879184246234725868837445363611620868096 rfl
  have hInt115 : (2097390743889467821388955102348370869368270181823077989383784278855877299001024013559275571528281265289707970870039848155847503384599048009854588090742232569738739437021071 : Int) * 1099511627776 < ((1919949821691 : Int)+1) * 1201128011181471335821860651242504803055327095539399567335283795876792266074280302389416598986804885025539321798507626917847145092695770984826728349696000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 908183747647955817880160076681829469950480516158171850200288121096915560364461658207852847327082482179822656802925574006329667505352891800580493623827162554636388379131903 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS002G038082E0LogY * q11EdgeS002G038082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS002G038082E0LogY) * q11EdgeS002G038082E0LogP6) / ((1 : Rat) - (q11EdgeS002G038082E0LogY ^ 2))))) + ((q11EdgeS002G038082E0LogK : Rat) * L2.lo))) = N3.frac (1919949821691) 1099511627776 := root129_rdn_cert (1919949821691 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (400376003727157111940620217080834934351775698513133189111761265292264088691426767463138866328934961675179773932835875639282381697565256994942242783232000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1919949821999 : Int)-1) * 400376003727157111940620217080834934351775698513133189111761265292264088691426767463138866328934961675179773932835875639282381697565256994942242783232000000000000000000000 < (699130248075186233061056640844625853474800250208855187707356853024207158855575625810021630166040863382465503993571687533151611662674438082046376952594103864769911911783803 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 360824318334548239540028269859121028078271705185845973001109035613662688340756683038459469806720695142114958734101305927088999708451946312855027035642425833541352321712127 rfl
  have hInt119 : (699130248075186233061056640844625853474800250208855187707356853024207158855575625810021630166040863382465503993571687533151611662674438082046376952594103864769911911783803 : Int) * 1099511627776 ≤ (1919949821999 : Int) * 400376003727157111940620217080834934351775698513133189111761265292264088691426767463138866328934961675179773932835875639282381697565256994942242783232000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 39551685392608872400591947221713906273503993327287216110652229678601400350670084424679396522214266533064815198734569712193381989113310682087215747589574166458647678287872 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS002G038082E0LogY * q11EdgeS002G038082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS002G038082E0LogY) * q11EdgeS002G038082E0LogP6) / ((1 : Rat) - (q11EdgeS002G038082E0LogY ^ 2))))) + ((q11EdgeS002G038082E0LogUp - q11EdgeS002G038082E0LogDown) / q11EdgeS002G038082E0LogDown)) + ((q11EdgeS002G038082E0LogK : Rat) * L2.hi))) = N3.frac (1919949821999) 1099511627776 := root129_rup_cert (1919949821999 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS002G038082E0LogPositive.lo = N3.frac (1919949821691) (1099511627776) := rfl
  have hBridge122 : q11EdgeS002G038082E0LogPositive.hi = N3.frac (1919949821999) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1919949821691 : Int) * 1099511627776 = (1919949821691 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS002G038082E0LogY * q11EdgeS002G038082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS002G038082E0LogY) * q11EdgeS002G038082E0LogP6) / ((1 : Rat) - (q11EdgeS002G038082E0LogY ^ 2))))) + ((q11EdgeS002G038082E0LogK : Rat) * L2.lo))) = q11EdgeS002G038082E0LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1919949821999 : Int) * 1099511627776 = (1919949821999 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS002G038082E0LogY * q11EdgeS002G038082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS002G038082E0LogY) * q11EdgeS002G038082E0LogP6) / ((1 : Rat) - (q11EdgeS002G038082E0LogY ^ 2))))) + ((q11EdgeS002G038082E0LogUp - q11EdgeS002G038082E0LogDown) / q11EdgeS002G038082E0LogDown)) + ((q11EdgeS002G038082E0LogK : Rat) * L2.hi))) = q11EdgeS002G038082E0LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS002G038082E0LogValue : QI := ⟨((1919949821691 : Rat) / 1099511627776), ((1919949821999 : Rat) / 1099511627776)⟩
theorem q11EdgeS002G038082E0LogValue_exact : logI q11EdgeS002G038082E0LogArgument = q11EdgeS002G038082E0LogValue := by
  refine q11LogI082_exact q11EdgeS002G038082E0LogArgument q11EdgeS002G038082E0LogK q11EdgeS002G038082E0LogPositive q11EdgeS002G038082E0LogValue q11EdgeS002G038082E0LogK_exact q11EdgeS002G038082E0LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G038082E0LogArgument = N3.frac (9106746188656637376958371793269775359784481) (1588565309224051698690396527212512025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1588565309224051698690396527212512025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1588565309224051698690396527212512024999999 rfl
  have hInt7 : (0 : Int) * 1588565309224051698690396527212512025000000 < (9106746188656637376958371793269775359784481 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9106746188656637376958371793269775359784480 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G038082E0LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G038082E0LogPositive.lo = N3.frac (1919949821691) (1099511627776) := rfl
  have hBridge10 : q11EdgeS002G038082E0LogPositive.hi = N3.frac (1919949821999) (1099511627776) := rfl
  have hBridge11 : q11EdgeS002G038082E0LogValue.lo = N3.frac (1919949821691) (1099511627776) := rfl
  have hBridge12 : q11EdgeS002G038082E0LogValue.hi = N3.frac (1919949821999) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1919949821691 : Int) * 1099511627776 = (1919949821691 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS002G038082E0LogPositive.lo = q11EdgeS002G038082E0LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1919949821999 : Int) * 1099511627776 = (1919949821999 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS002G038082E0LogPositive.hi = q11EdgeS002G038082E0LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G038082E0AtanMagnitude : Rat := ((3006440473248948785809 : Rat) / 260886698525000000000)
def q11EdgeS002G038082E0AtanReduced : Rat := ((260886698525000000000 : Rat) / 3006440473248948785809)
def q11EdgeS002G038082E0AtanRatio : Rat := ((260886698525000000000 : Rat) / 3006440473248948785809)
def q11EdgeS002G038082E0AtanDown : Rat := ((95411155189 : Rat) / 1099511627776)
def q11EdgeS002G038082E0AtanUp : Rat := ((47705577595 : Rat) / 549755813888)
def q11EdgeS002G038082E0AtanIndex : Nat := 0
theorem q11EdgeS002G038082E0AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G038082E0AtanArgument = q11EdgeS002G038082E0AtanMagnitude := by
  have hBridge1 : q11EdgeS002G038082E0AtanArgument = N3.frac (3006440473248948785809) (260886698525000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (260886698525000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 260886698524999999999 rfl
  have hInt5 : (0 : Int) * 260886698525000000000 ≤ (3006440473248948785809 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3006440473248948785809 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G038082E0AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G038082E0AtanMagnitude = N3.frac (3006440473248948785809) (260886698525000000000) := rfl
  have hInt8 : (260886698525000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (260886698525000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (3006440473248948785809 : Int) * 260886698525000000000 = (3006440473248948785809 : Int) * 260886698525000000000 := rfl
  have hBridge11 : q11EdgeS002G038082E0AtanArgument = q11EdgeS002G038082E0AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G038082E0AtanReduced_exact : q11AtanPArg082 q11EdgeS002G038082E0AtanMagnitude = q11EdgeS002G038082E0AtanReduced := by
  have hBridge1 : q11EdgeS002G038082E0AtanMagnitude = N3.frac (3006440473248948785809) (260886698525000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (260886698525000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 260886698524999999999 rfl
  have hInt5 : (1 : Int) * 260886698525000000000 < (3006440473248948785809 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2745553774723948785808 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G038082E0AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (260886698525000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (3006440473248948785809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (3006440473248948785809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 260886698525000000000 * (3006440473248948785809 : Int) = (260886698525000000000 : Int) * 1 * (3006440473248948785809 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G038082E0AtanMagnitude) = N3.frac (260886698525000000000) (3006440473248948785809) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G038082E0AtanReduced = N3.frac (260886698525000000000) (3006440473248948785809) := rfl
  have hInt14 : (3006440473248948785809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3006440473248948785809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (260886698525000000000 : Int) * 3006440473248948785809 = (260886698525000000000 : Int) * 3006440473248948785809 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G038082E0AtanMagnitude) = q11EdgeS002G038082E0AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G038082E0AtanIndex_exact : atIdx q11EdgeS002G038082E0AtanReduced = q11EdgeS002G038082E0AtanIndex := by
  have hBridge1 : q11EdgeS002G038082E0AtanReduced = N3.frac (260886698525000000000) (3006440473248948785809) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (3006440473248948785809 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3006440473248948785808 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (260886698525000000000 : Int) * 8 < (1 : Int) * 3006440473248948785809 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 919346885048948785808 rfl
  have hBridge13 : q11EdgeS002G038082E0AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS002G038082E0AtanIndex]
theorem q11EdgeS002G038082E0AtanRatio_exact : (q11EdgeS002G038082E0AtanReduced - (q11EdgeS002G038082E0AtanIndex : Rat) / 4) / (1 + q11EdgeS002G038082E0AtanReduced * ((q11EdgeS002G038082E0AtanIndex : Rat) / 4)) = q11EdgeS002G038082E0AtanRatio := by
  have hBridge1 : q11EdgeS002G038082E0AtanReduced = N3.frac (260886698525000000000) (3006440473248948785809) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS002G038082E0AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS002G038082E0AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS002G038082E0AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G038082E0AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (3006440473248948785809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3006440473248948785809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((260886698525000000000 : Int) * 1 - (0 : Int) * 3006440473248948785809) * (3006440473248948785809 : Int) = (260886698525000000000 : Int) * 3006440473248948785809 * 1 := rfl
  have hBridge16 : (q11EdgeS002G038082E0AtanReduced - ((q11EdgeS002G038082E0AtanIndex : Rat) / (4 : Rat))) = N3.frac (260886698525000000000) (3006440473248948785809) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (3006440473248948785809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (260886698525000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3006440473248948785809 * 1 := rfl
  have hBridge22 : (q11EdgeS002G038082E0AtanReduced * ((q11EdgeS002G038082E0AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G038082E0AtanReduced * ((q11EdgeS002G038082E0AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (3006440473248948785809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3006440473248948785809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (260886698525000000000 : Int) * 1 * (3006440473248948785809 : Int) = (260886698525000000000 : Int) * 3006440473248948785809 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G038082E0AtanReduced - ((q11EdgeS002G038082E0AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G038082E0AtanReduced * ((q11EdgeS002G038082E0AtanIndex : Rat) / (4 : Rat))))) = N3.frac (260886698525000000000) (3006440473248948785809) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G038082E0AtanRatio = N3.frac (260886698525000000000) (3006440473248948785809) := rfl
  have hInt35 : (3006440473248948785809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (3006440473248948785809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (260886698525000000000 : Int) * 3006440473248948785809 = (260886698525000000000 : Int) * 3006440473248948785809 := rfl
  have hBridge38 : ((q11EdgeS002G038082E0AtanReduced - ((q11EdgeS002G038082E0AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G038082E0AtanReduced * ((q11EdgeS002G038082E0AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G038082E0AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G038082E0AtanDown_exact : rdn q11EdgeS002G038082E0AtanRatio = q11EdgeS002G038082E0AtanDown := by
  have hBridge1 : q11EdgeS002G038082E0AtanRatio = N3.frac (260886698525000000000) (3006440473248948785809) := rfl
  have hInt2 : 0 < (3006440473248948785809 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (95411155189 : Int) * 3006440473248948785809 ≤ (260886698525000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 683272596464380087099 rfl
  have hInt4 : (260886698525000000000 : Int) * 1099511627776 < ((95411155189 : Int)+1) * 3006440473248948785809 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2323167876784568698709 rfl
  have hBridge5 : (rdn q11EdgeS002G038082E0AtanRatio) = N3.frac (95411155189) 1099511627776 := root129_rdn_cert (95411155189 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G038082E0AtanDown = N3.frac (95411155189) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (95411155189 : Int) * 1099511627776 = (95411155189 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G038082E0AtanRatio) = q11EdgeS002G038082E0AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G038082E0AtanUp_exact : rup q11EdgeS002G038082E0AtanRatio = q11EdgeS002G038082E0AtanUp := by
  have hBridge1 : q11EdgeS002G038082E0AtanRatio = N3.frac (260886698525000000000) (3006440473248948785809) := rfl
  have hInt2 : 0 < (3006440473248948785809 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((95411155190 : Int)-1) * 3006440473248948785809 < (260886698525000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 683272596464380087098 rfl
  have hInt4 : (260886698525000000000 : Int) * 1099511627776 ≤ (95411155190 : Int) * 3006440473248948785809 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2323167876784568698710 rfl
  have hBridge5 : (rup q11EdgeS002G038082E0AtanRatio) = N3.frac (95411155190) 1099511627776 := root129_rup_cert (95411155190 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G038082E0AtanUp = N3.frac (47705577595) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (95411155190 : Int) * 549755813888 = (47705577595 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G038082E0AtanRatio) = q11EdgeS002G038082E0AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G038082E0AtanH0 : Rat := ((1275019764021916836989488599208927316960196485738639123074593619435141381971809866427944727024224371450635441755512178712539 : Rat) / (495 * 2 ^ 400))
def q11EdgeS002G038082E0AtanH1 : Rat := ((350854047852997973989175997133201216111479177362827985505949859187888936151720425591875283360667661 : Rat) / (495 * 2 ^ 320))
def q11EdgeS002G038082E0AtanH2 : Rat := ((173982519388448452937082559436776271157920179687589539567557327876733201099 : Rat) / (495 * 2 ^ 240))
def q11EdgeS002G038082E0AtanH3 : Rat := ((143846482454511975955141314625393025321877279481615 : Rat) / (693 * 2 ^ 160))
def q11EdgeS002G038082E0AtanH4 : Rat := ((13216254418950425947136447 : Rat) / (99 * 2 ^ 80))
def q11EdgeS002G038082E0AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G038082E0AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G038082E0AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G038082E0AtanP1 : Rat := ((9103288534499441625721 : Rat) / (1 * 2 ^ 80))
def q11EdgeS002G038082E0AtanP2 : Rat := ((82869862142348991605906039503530835448769841 : Rat) / (1 * 2 ^ 160))
def q11EdgeS002G038082E0AtanP3 : Rat := ((754388265895994909784156628383242001771043126156490039998594680361 : Rat) / (1 * 2 ^ 240))
def q11EdgeS002G038082E0AtanP4 : Rat := ((6867414051491926600704419168466605788158169020756991410954007813675728724488840191165281 : Rat) / (1 * 2 ^ 320))
def q11EdgeS002G038082E0AtanP5 : Rat := ((62516051596606813456138502366394087166526289598627672377687671715944372961756446734071354675985406364051792601 : Rat) / (1 * 2 ^ 400))
def q11EdgeS002G038082E0AtanP6 : Rat := ((569101655721566316684609765107686352977249389203762424620337356627803011653167689403675105676262173245794259918962183803287759090321 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS002G038082E0AtanH6_exact : hsum (-q11EdgeS002G038082E0AtanDown ^ 2) 6 0 = q11EdgeS002G038082E0AtanH6 := by
  have hBridge1 : q11EdgeS002G038082E0AtanDown = N3.frac (95411155189) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (95411155189 : Int) * (95411155189 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9103288534499441625721 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G038082E0AtanDown * q11EdgeS002G038082E0AtanDown) = N3.frac (9103288534499441625721) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G038082E0AtanDown ^ 2) = (q11EdgeS002G038082E0AtanDown * q11EdgeS002G038082E0AtanDown) := pow_two q11EdgeS002G038082E0AtanDown
  have hBridge8 : (q11EdgeS002G038082E0AtanDown ^ 2) = N3.frac (9103288534499441625721) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G038082E0AtanDown ^ 2)) = N3.frac (-9103288534499441625721) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (9103288534499441625721) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G038082E0AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G038082E0AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G038082E0AtanH5_exact : hsum (-q11EdgeS002G038082E0AtanDown ^ 2) 5 1 = q11EdgeS002G038082E0AtanH5 := by
  have hBridge1 : q11EdgeS002G038082E0AtanDown = N3.frac (95411155189) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (95411155189 : Int) * (95411155189 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9103288534499441625721 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G038082E0AtanDown * q11EdgeS002G038082E0AtanDown) = N3.frac (9103288534499441625721) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G038082E0AtanDown ^ 2) = (q11EdgeS002G038082E0AtanDown * q11EdgeS002G038082E0AtanDown) := pow_two q11EdgeS002G038082E0AtanDown
  have hBridge8 : (q11EdgeS002G038082E0AtanDown ^ 2) = N3.frac (9103288534499441625721) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G038082E0AtanDown ^ 2)) = N3.frac (-9103288534499441625721) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (9103288534499441625721) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G038082E0AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G038082E0AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-9103288534499441625721 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G038082E0AtanDown ^ 2)) * q11EdgeS002G038082E0AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G038082E0AtanDown ^ 2)) * q11EdgeS002G038082E0AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G038082E0AtanDown ^ 2)) * q11EdgeS002G038082E0AtanH6)) = q11EdgeS002G038082E0AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G038082E0AtanDown ^ 2) 5 0 q11EdgeS002G038082E0AtanH6 q11EdgeS002G038082E0AtanH5 q11EdgeS002G038082E0AtanH6_exact hBridge33
private theorem root158SharedFracBridge_4e09e34eb231d113 : q11EdgeS002G038082E0AtanH4 = N3.frac (13216254418950425947136447) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS002G038082E0AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G038082E0AtanH4_exact : hsum (-q11EdgeS002G038082E0AtanDown ^ 2) 4 2 = q11EdgeS002G038082E0AtanH4 := by
  have hBridge1 : q11EdgeS002G038082E0AtanDown = N3.frac (95411155189) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (95411155189 : Int) * (95411155189 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9103288534499441625721 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G038082E0AtanDown * q11EdgeS002G038082E0AtanDown) = N3.frac (9103288534499441625721) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G038082E0AtanDown ^ 2) = (q11EdgeS002G038082E0AtanDown * q11EdgeS002G038082E0AtanDown) := pow_two q11EdgeS002G038082E0AtanDown
  have hBridge8 : (q11EdgeS002G038082E0AtanDown ^ 2) = N3.frac (9103288534499441625721) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G038082E0AtanDown ^ 2)) = N3.frac (-9103288534499441625721) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (9103288534499441625721) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G038082E0AtanH4 = N3.frac (13216254418950425947136447) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_4e09e34eb231d113
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G038082E0AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-9103288534499441625721 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-9103288534499441625721 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G038082E0AtanDown ^ 2)) * q11EdgeS002G038082E0AtanH5) = N3.frac (-9103288534499441625721) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-9103288534499441625721 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13216254418950425947136447 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G038082E0AtanDown ^ 2)) * q11EdgeS002G038082E0AtanH5)) = N3.frac (13216254418950425947136447) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13216254418950425947136447 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13216254418950425947136447 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G038082E0AtanDown ^ 2)) * q11EdgeS002G038082E0AtanH5)) = q11EdgeS002G038082E0AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G038082E0AtanDown ^ 2) 4 1 q11EdgeS002G038082E0AtanH5 q11EdgeS002G038082E0AtanH4 q11EdgeS002G038082E0AtanH5_exact hBridge33
private theorem root158SharedFracBridge_16bf70bb585c5216 : q11EdgeS002G038082E0AtanH3 = N3.frac (143846482454511975955141314625393025321877279481615) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS002G038082E0AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G038082E0AtanH3_exact : hsum (-q11EdgeS002G038082E0AtanDown ^ 2) 3 3 = q11EdgeS002G038082E0AtanH3 := by
  have hBridge1 : q11EdgeS002G038082E0AtanDown = N3.frac (95411155189) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (95411155189 : Int) * (95411155189 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9103288534499441625721 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G038082E0AtanDown * q11EdgeS002G038082E0AtanDown) = N3.frac (9103288534499441625721) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G038082E0AtanDown ^ 2) = (q11EdgeS002G038082E0AtanDown * q11EdgeS002G038082E0AtanDown) := pow_two q11EdgeS002G038082E0AtanDown
  have hBridge8 : (q11EdgeS002G038082E0AtanDown ^ 2) = N3.frac (9103288534499441625721) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G038082E0AtanDown ^ 2)) = N3.frac (-9103288534499441625721) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (9103288534499441625721) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G038082E0AtanH3 = N3.frac (143846482454511975955141314625393025321877279481615) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_16bf70bb585c5216
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G038082E0AtanH4 = N3.frac (13216254418950425947136447) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_4e09e34eb231d113
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-9103288534499441625721 : Int) * (13216254418950425947136447 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-120311377321058992431926259074141946294291753287 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G038082E0AtanDown ^ 2)) * q11EdgeS002G038082E0AtanH4) = N3.frac (-120311377321058992431926259074141946294291753287) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-120311377321058992431926259074141946294291753287 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (143846482454511975955141314625393025321877279481615 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G038082E0AtanDown ^ 2)) * q11EdgeS002G038082E0AtanH4)) = N3.frac (143846482454511975955141314625393025321877279481615) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (143846482454511975955141314625393025321877279481615 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (143846482454511975955141314625393025321877279481615 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G038082E0AtanDown ^ 2)) * q11EdgeS002G038082E0AtanH4)) = q11EdgeS002G038082E0AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G038082E0AtanDown ^ 2) 3 2 q11EdgeS002G038082E0AtanH4 q11EdgeS002G038082E0AtanH3 q11EdgeS002G038082E0AtanH4_exact hBridge33
private theorem root158SharedFracBridge_d1ceaaea185d75b5 : q11EdgeS002G038082E0AtanH2 = N3.frac (173982519388448452937082559436776271157920179687589539567557327876733201099) (((495 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS002G038082E0AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G038082E0AtanH2_exact : hsum (-q11EdgeS002G038082E0AtanDown ^ 2) 2 4 = q11EdgeS002G038082E0AtanH2 := by
  have hBridge1 : q11EdgeS002G038082E0AtanDown = N3.frac (95411155189) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (95411155189 : Int) * (95411155189 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9103288534499441625721 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G038082E0AtanDown * q11EdgeS002G038082E0AtanDown) = N3.frac (9103288534499441625721) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G038082E0AtanDown ^ 2) = (q11EdgeS002G038082E0AtanDown * q11EdgeS002G038082E0AtanDown) := pow_two q11EdgeS002G038082E0AtanDown
  have hBridge8 : (q11EdgeS002G038082E0AtanDown ^ 2) = N3.frac (9103288534499441625721) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G038082E0AtanDown ^ 2)) = N3.frac (-9103288534499441625721) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (9103288534499441625721) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G038082E0AtanH2 = N3.frac (173982519388448452937082559436776271157920179687589539567557327876733201099) (((495 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_d1ceaaea185d75b5
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G038082E0AtanH3 = N3.frac (143846482454511975955141314625393025321877279481615) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_16bf70bb585c5216
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((99 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-9103288534499441625721 : Int) * (143846482454511975955141314625393025321877279481615 : Int) * (((99 * 2 ^ 240 : Nat) : Int) : Int) = (-187068004922319138332778627354532381800145220619347457296337210247231345 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G038082E0AtanDown ^ 2)) * q11EdgeS002G038082E0AtanH3) = N3.frac (-187068004922319138332778627354532381800145220619347457296337210247231345) (((99 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 240 : Nat) : Int) + (-187068004922319138332778627354532381800145220619347457296337210247231345 : Int) * 5) * (((495 * 2 ^ 240 : Nat) : Int) : Int) = (173982519388448452937082559436776271157920179687589539567557327876733201099 : Int) * 5 * ((99 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G038082E0AtanDown ^ 2)) * q11EdgeS002G038082E0AtanH3)) = N3.frac (173982519388448452937082559436776271157920179687589539567557327876733201099) (((495 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (173982519388448452937082559436776271157920179687589539567557327876733201099 : Int) * ((495 * 2 ^ 240 : Nat) : Int) = (173982519388448452937082559436776271157920179687589539567557327876733201099 : Int) * ((495 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G038082E0AtanDown ^ 2)) * q11EdgeS002G038082E0AtanH3)) = q11EdgeS002G038082E0AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G038082E0AtanDown ^ 2) 2 3 q11EdgeS002G038082E0AtanH3 q11EdgeS002G038082E0AtanH2 q11EdgeS002G038082E0AtanH3_exact hBridge33
private theorem root158SharedFracBridge_d527c9e792d25899 : q11EdgeS002G038082E0AtanH1 = N3.frac (350854047852997973989175997133201216111479177362827985505949859187888936151720425591875283360667661) (((495 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS002G038082E0AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G038082E0AtanH1_exact : hsum (-q11EdgeS002G038082E0AtanDown ^ 2) 1 5 = q11EdgeS002G038082E0AtanH1 := by
  have hBridge1 : q11EdgeS002G038082E0AtanDown = N3.frac (95411155189) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (95411155189 : Int) * (95411155189 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9103288534499441625721 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G038082E0AtanDown * q11EdgeS002G038082E0AtanDown) = N3.frac (9103288534499441625721) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G038082E0AtanDown ^ 2) = (q11EdgeS002G038082E0AtanDown * q11EdgeS002G038082E0AtanDown) := pow_two q11EdgeS002G038082E0AtanDown
  have hBridge8 : (q11EdgeS002G038082E0AtanDown ^ 2) = N3.frac (9103288534499441625721) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G038082E0AtanDown ^ 2)) = N3.frac (-9103288534499441625721) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (9103288534499441625721) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G038082E0AtanH1 = N3.frac (350854047852997973989175997133201216111479177362827985505949859187888936151720425591875283360667661) (((495 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_d527c9e792d25899
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G038082E0AtanH2 = N3.frac (173982519388448452937082559436776271157920179687589539567557327876733201099) (((495 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_d1ceaaea185d75b5
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt22 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt23 : (-9103288534499441625721 : Int) * (173982519388448452937082559436776271157920179687589539567557327876733201099 : Int) * (((495 * 2 ^ 320 : Nat) : Int) : Int) = (-1583813073952189606002584384774882797967068826019721535312006102777318602085265161913460983867379 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((495 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G038082E0AtanDown ^ 2)) * q11EdgeS002G038082E0AtanH2) = N3.frac (-1583813073952189606002584384774882797967068826019721535312006102777318602085265161913460983867379) (((495 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt27 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((495 * 2 ^ 320 : Nat) : Int) + (-1583813073952189606002584384774882797967068826019721535312006102777318602085265161913460983867379 : Int) * 3) * (((495 * 2 ^ 320 : Nat) : Int) : Int) = (350854047852997973989175997133201216111479177362827985505949859187888936151720425591875283360667661 : Int) * 3 * ((495 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G038082E0AtanDown ^ 2)) * q11EdgeS002G038082E0AtanH2)) = N3.frac (350854047852997973989175997133201216111479177362827985505949859187888936151720425591875283360667661) (((495 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (350854047852997973989175997133201216111479177362827985505949859187888936151720425591875283360667661 : Int) * ((495 * 2 ^ 320 : Nat) : Int) = (350854047852997973989175997133201216111479177362827985505949859187888936151720425591875283360667661 : Int) * ((495 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G038082E0AtanDown ^ 2)) * q11EdgeS002G038082E0AtanH2)) = q11EdgeS002G038082E0AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G038082E0AtanDown ^ 2) 1 4 q11EdgeS002G038082E0AtanH2 q11EdgeS002G038082E0AtanH1 q11EdgeS002G038082E0AtanH2_exact hBridge33
private theorem root158SharedFracBridge_f3d88047c88cb740 : q11EdgeS002G038082E0AtanH0 = N3.frac (1275019764021916836989488599208927316960196485738639123074593619435141381971809866427944727024224371450635441755512178712539) (((495 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS002G038082E0AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G038082E0AtanH0_exact : hsum (-q11EdgeS002G038082E0AtanDown ^ 2) 0 6 = q11EdgeS002G038082E0AtanH0 := by
  have hBridge1 : q11EdgeS002G038082E0AtanDown = N3.frac (95411155189) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (95411155189 : Int) * (95411155189 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9103288534499441625721 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G038082E0AtanDown * q11EdgeS002G038082E0AtanDown) = N3.frac (9103288534499441625721) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G038082E0AtanDown ^ 2) = (q11EdgeS002G038082E0AtanDown * q11EdgeS002G038082E0AtanDown) := pow_two q11EdgeS002G038082E0AtanDown
  have hBridge8 : (q11EdgeS002G038082E0AtanDown ^ 2) = N3.frac (9103288534499441625721) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G038082E0AtanDown ^ 2)) = N3.frac (-9103288534499441625721) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (9103288534499441625721) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G038082E0AtanH0 = N3.frac (1275019764021916836989488599208927316960196485738639123074593619435141381971809866427944727024224371450635441755512178712539) (((495 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_f3d88047c88cb740
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G038082E0AtanH1 = N3.frac (350854047852997973989175997133201216111479177362827985505949859187888936151720425591875283360667661) (((495 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_d527c9e792d25899
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt22 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt23 : (-9103288534499441625721 : Int) * (350854047852997973989175997133201216111479177362827985505949859187888936151720425591875283360667661 : Int) * (((495 * 2 ^ 400 : Nat) : Int) : Int) = (-3193925631102914890191390932563560833007881711826515776582762052479190926526524913729722849443855110136628370997830508581 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((495 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G038082E0AtanDown ^ 2)) * q11EdgeS002G038082E0AtanH1) = N3.frac (-3193925631102914890191390932563560833007881711826515776582762052479190926526524913729722849443855110136628370997830508581) (((495 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt27 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((495 * 2 ^ 400 : Nat) : Int) + (-3193925631102914890191390932563560833007881711826515776582762052479190926526524913729722849443855110136628370997830508581 : Int) * 1) * (((495 * 2 ^ 400 : Nat) : Int) : Int) = (1275019764021916836989488599208927316960196485738639123074593619435141381971809866427944727024224371450635441755512178712539 : Int) * 1 * ((495 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G038082E0AtanDown ^ 2)) * q11EdgeS002G038082E0AtanH1)) = N3.frac (1275019764021916836989488599208927316960196485738639123074593619435141381971809866427944727024224371450635441755512178712539) (((495 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (1275019764021916836989488599208927316960196485738639123074593619435141381971809866427944727024224371450635441755512178712539 : Int) * ((495 * 2 ^ 400 : Nat) : Int) = (1275019764021916836989488599208927316960196485738639123074593619435141381971809866427944727024224371450635441755512178712539 : Int) * ((495 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G038082E0AtanDown ^ 2)) * q11EdgeS002G038082E0AtanH1)) = q11EdgeS002G038082E0AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G038082E0AtanDown ^ 2) 0 5 q11EdgeS002G038082E0AtanH1 q11EdgeS002G038082E0AtanH0 q11EdgeS002G038082E0AtanH1_exact hBridge33
theorem q11EdgeS002G038082E0AtanP0_exact : (q11EdgeS002G038082E0AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G038082E0AtanP0 := by
  have hBridge1 : q11EdgeS002G038082E0AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G038082E0AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_3efdc5c9e9e441d5 : q11EdgeS002G038082E0AtanP1 = N3.frac (9103288534499441625721) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS002G038082E0AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G038082E0AtanP1_exact : (q11EdgeS002G038082E0AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G038082E0AtanP1 := by
  have hBridge1 : q11EdgeS002G038082E0AtanP1 = N3.frac (9103288534499441625721) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_3efdc5c9e9e441d5
  have hBridge2 : q11EdgeS002G038082E0AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G038082E0AtanDown = N3.frac (95411155189) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (95411155189 : Int) * (95411155189 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9103288534499441625721 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G038082E0AtanDown * q11EdgeS002G038082E0AtanDown) = N3.frac (9103288534499441625721) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G038082E0AtanDown ^ 2) = (q11EdgeS002G038082E0AtanDown * q11EdgeS002G038082E0AtanDown) := pow_two q11EdgeS002G038082E0AtanDown
  have hBridge10 : (q11EdgeS002G038082E0AtanDown ^ 2) = N3.frac (9103288534499441625721) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (9103288534499441625721 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9103288534499441625721 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G038082E0AtanP0 * (q11EdgeS002G038082E0AtanDown ^ 2)) = N3.frac (9103288534499441625721) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (9103288534499441625721 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (9103288534499441625721 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G038082E0AtanP0 * (q11EdgeS002G038082E0AtanDown ^ 2)) = q11EdgeS002G038082E0AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G038082E0AtanDown ^ 2) 0 q11EdgeS002G038082E0AtanP0 q11EdgeS002G038082E0AtanP1 q11EdgeS002G038082E0AtanP0_exact hBridge19
private theorem root158SharedFracBridge_4f26aa5752268545 : q11EdgeS002G038082E0AtanP2 = N3.frac (82869862142348991605906039503530835448769841) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS002G038082E0AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G038082E0AtanP2_exact : (q11EdgeS002G038082E0AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G038082E0AtanP2 := by
  have hBridge1 : q11EdgeS002G038082E0AtanP2 = N3.frac (82869862142348991605906039503530835448769841) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_4f26aa5752268545
  have hBridge2 : q11EdgeS002G038082E0AtanP1 = N3.frac (9103288534499441625721) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_3efdc5c9e9e441d5
  have hBridge3 : q11EdgeS002G038082E0AtanDown = N3.frac (95411155189) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (95411155189 : Int) * (95411155189 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9103288534499441625721 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G038082E0AtanDown * q11EdgeS002G038082E0AtanDown) = N3.frac (9103288534499441625721) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G038082E0AtanDown ^ 2) = (q11EdgeS002G038082E0AtanDown * q11EdgeS002G038082E0AtanDown) := pow_two q11EdgeS002G038082E0AtanDown
  have hBridge10 : (q11EdgeS002G038082E0AtanDown ^ 2) = N3.frac (9103288534499441625721) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (9103288534499441625721 : Int) * (9103288534499441625721 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (82869862142348991605906039503530835448769841 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G038082E0AtanP1 * (q11EdgeS002G038082E0AtanDown ^ 2)) = N3.frac (82869862142348991605906039503530835448769841) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (82869862142348991605906039503530835448769841 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (82869862142348991605906039503530835448769841 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G038082E0AtanP1 * (q11EdgeS002G038082E0AtanDown ^ 2)) = q11EdgeS002G038082E0AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G038082E0AtanDown ^ 2) 1 q11EdgeS002G038082E0AtanP1 q11EdgeS002G038082E0AtanP2 q11EdgeS002G038082E0AtanP1_exact hBridge19
private theorem root158SharedFracBridge_f12700dfa870dd38 : q11EdgeS002G038082E0AtanP3 = N3.frac (754388265895994909784156628383242001771043126156490039998594680361) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS002G038082E0AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G038082E0AtanP3_exact : (q11EdgeS002G038082E0AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G038082E0AtanP3 := by
  have hBridge1 : q11EdgeS002G038082E0AtanP3 = N3.frac (754388265895994909784156628383242001771043126156490039998594680361) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_f12700dfa870dd38
  have hBridge2 : q11EdgeS002G038082E0AtanP2 = N3.frac (82869862142348991605906039503530835448769841) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_4f26aa5752268545
  have hBridge3 : q11EdgeS002G038082E0AtanDown = N3.frac (95411155189) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (95411155189 : Int) * (95411155189 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9103288534499441625721 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G038082E0AtanDown * q11EdgeS002G038082E0AtanDown) = N3.frac (9103288534499441625721) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G038082E0AtanDown ^ 2) = (q11EdgeS002G038082E0AtanDown * q11EdgeS002G038082E0AtanDown) := pow_two q11EdgeS002G038082E0AtanDown
  have hBridge10 : (q11EdgeS002G038082E0AtanDown ^ 2) = N3.frac (9103288534499441625721) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (82869862142348991605906039503530835448769841 : Int) * (9103288534499441625721 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (754388265895994909784156628383242001771043126156490039998594680361 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G038082E0AtanP2 * (q11EdgeS002G038082E0AtanDown ^ 2)) = N3.frac (754388265895994909784156628383242001771043126156490039998594680361) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (754388265895994909784156628383242001771043126156490039998594680361 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (754388265895994909784156628383242001771043126156490039998594680361 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G038082E0AtanP2 * (q11EdgeS002G038082E0AtanDown ^ 2)) = q11EdgeS002G038082E0AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G038082E0AtanDown ^ 2) 2 q11EdgeS002G038082E0AtanP2 q11EdgeS002G038082E0AtanP3 q11EdgeS002G038082E0AtanP2_exact hBridge19
private theorem root158SharedFracBridge_865aa83530b46c68 : q11EdgeS002G038082E0AtanP4 = N3.frac (6867414051491926600704419168466605788158169020756991410954007813675728724488840191165281) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS002G038082E0AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G038082E0AtanP4_exact : (q11EdgeS002G038082E0AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G038082E0AtanP4 := by
  have hBridge1 : q11EdgeS002G038082E0AtanP4 = N3.frac (6867414051491926600704419168466605788158169020756991410954007813675728724488840191165281) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_865aa83530b46c68
  have hBridge2 : q11EdgeS002G038082E0AtanP3 = N3.frac (754388265895994909784156628383242001771043126156490039998594680361) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_f12700dfa870dd38
  have hBridge3 : q11EdgeS002G038082E0AtanDown = N3.frac (95411155189) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (95411155189 : Int) * (95411155189 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9103288534499441625721 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G038082E0AtanDown * q11EdgeS002G038082E0AtanDown) = N3.frac (9103288534499441625721) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G038082E0AtanDown ^ 2) = (q11EdgeS002G038082E0AtanDown * q11EdgeS002G038082E0AtanDown) := pow_two q11EdgeS002G038082E0AtanDown
  have hBridge10 : (q11EdgeS002G038082E0AtanDown ^ 2) = N3.frac (9103288534499441625721) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (754388265895994909784156628383242001771043126156490039998594680361 : Int) * (9103288534499441625721 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (6867414051491926600704419168466605788158169020756991410954007813675728724488840191165281 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G038082E0AtanP3 * (q11EdgeS002G038082E0AtanDown ^ 2)) = N3.frac (6867414051491926600704419168466605788158169020756991410954007813675728724488840191165281) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (6867414051491926600704419168466605788158169020756991410954007813675728724488840191165281 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (6867414051491926600704419168466605788158169020756991410954007813675728724488840191165281 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G038082E0AtanP3 * (q11EdgeS002G038082E0AtanDown ^ 2)) = q11EdgeS002G038082E0AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G038082E0AtanDown ^ 2) 3 q11EdgeS002G038082E0AtanP3 q11EdgeS002G038082E0AtanP4 q11EdgeS002G038082E0AtanP3_exact hBridge19
private theorem root158SharedFracBridge_47dd006523d66289 : q11EdgeS002G038082E0AtanP5 = N3.frac (62516051596606813456138502366394087166526289598627672377687671715944372961756446734071354675985406364051792601) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS002G038082E0AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G038082E0AtanP5_exact : (q11EdgeS002G038082E0AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G038082E0AtanP5 := by
  have hBridge1 : q11EdgeS002G038082E0AtanP5 = N3.frac (62516051596606813456138502366394087166526289598627672377687671715944372961756446734071354675985406364051792601) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_47dd006523d66289
  have hBridge2 : q11EdgeS002G038082E0AtanP4 = N3.frac (6867414051491926600704419168466605788158169020756991410954007813675728724488840191165281) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_865aa83530b46c68
  have hBridge3 : q11EdgeS002G038082E0AtanDown = N3.frac (95411155189) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (95411155189 : Int) * (95411155189 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9103288534499441625721 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G038082E0AtanDown * q11EdgeS002G038082E0AtanDown) = N3.frac (9103288534499441625721) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G038082E0AtanDown ^ 2) = (q11EdgeS002G038082E0AtanDown * q11EdgeS002G038082E0AtanDown) := pow_two q11EdgeS002G038082E0AtanDown
  have hBridge10 : (q11EdgeS002G038082E0AtanDown ^ 2) = N3.frac (9103288534499441625721) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (6867414051491926600704419168466605788158169020756991410954007813675728724488840191165281 : Int) * (9103288534499441625721 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (62516051596606813456138502366394087166526289598627672377687671715944372961756446734071354675985406364051792601 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G038082E0AtanP4 * (q11EdgeS002G038082E0AtanDown ^ 2)) = N3.frac (62516051596606813456138502366394087166526289598627672377687671715944372961756446734071354675985406364051792601) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (62516051596606813456138502366394087166526289598627672377687671715944372961756446734071354675985406364051792601 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (62516051596606813456138502366394087166526289598627672377687671715944372961756446734071354675985406364051792601 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G038082E0AtanP4 * (q11EdgeS002G038082E0AtanDown ^ 2)) = q11EdgeS002G038082E0AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G038082E0AtanDown ^ 2) 4 q11EdgeS002G038082E0AtanP4 q11EdgeS002G038082E0AtanP5 q11EdgeS002G038082E0AtanP4_exact hBridge19
private theorem root158SharedFracBridge_6911281d7ee26942 : q11EdgeS002G038082E0AtanP6 = N3.frac (569101655721566316684609765107686352977249389203762424620337356627803011653167689403675105676262173245794259918962183803287759090321) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS002G038082E0AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G038082E0AtanP6_exact : (q11EdgeS002G038082E0AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G038082E0AtanP6 := by
  have hBridge1 : q11EdgeS002G038082E0AtanP6 = N3.frac (569101655721566316684609765107686352977249389203762424620337356627803011653167689403675105676262173245794259918962183803287759090321) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_6911281d7ee26942
  have hBridge2 : q11EdgeS002G038082E0AtanP5 = N3.frac (62516051596606813456138502366394087166526289598627672377687671715944372961756446734071354675985406364051792601) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_47dd006523d66289
  have hBridge3 : q11EdgeS002G038082E0AtanDown = N3.frac (95411155189) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (95411155189 : Int) * (95411155189 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9103288534499441625721 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G038082E0AtanDown * q11EdgeS002G038082E0AtanDown) = N3.frac (9103288534499441625721) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G038082E0AtanDown ^ 2) = (q11EdgeS002G038082E0AtanDown * q11EdgeS002G038082E0AtanDown) := pow_two q11EdgeS002G038082E0AtanDown
  have hBridge10 : (q11EdgeS002G038082E0AtanDown ^ 2) = N3.frac (9103288534499441625721) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (62516051596606813456138502366394087166526289598627672377687671715944372961756446734071354675985406364051792601 : Int) * (9103288534499441625721 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (569101655721566316684609765107686352977249389203762424620337356627803011653167689403675105676262173245794259918962183803287759090321 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G038082E0AtanP5 * (q11EdgeS002G038082E0AtanDown ^ 2)) = N3.frac (569101655721566316684609765107686352977249389203762424620337356627803011653167689403675105676262173245794259918962183803287759090321) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (569101655721566316684609765107686352977249389203762424620337356627803011653167689403675105676262173245794259918962183803287759090321 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (569101655721566316684609765107686352977249389203762424620337356627803011653167689403675105676262173245794259918962183803287759090321 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G038082E0AtanP5 * (q11EdgeS002G038082E0AtanDown ^ 2)) = q11EdgeS002G038082E0AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G038082E0AtanDown ^ 2) 5 q11EdgeS002G038082E0AtanP5 q11EdgeS002G038082E0AtanP6 q11EdgeS002G038082E0AtanP5_exact hBridge19
def q11EdgeS002G038082E0AtanSeries : QI := ⟨((1911873159820195905005156805649542744651128821322303939492790326002588179931089581965974603324065952243968774083697528896038422841088199206372813955606072956693 : Rat) / (6435 * 2 ^ 520)), ((1911873159840338112586368659199962519742891774856717611816762494239826611508998210962628187427818685267593212604865970028979621027868257982193714827326887651563 : Rat) / (6435 * 2 ^ 520))⟩
def q11EdgeS002G038082E0AtanShifted : QI := ⟨((1911873159820195905005156805649542744651128821322303939492790326002588179931089581965974603324065952243968774083697528896038422841088199206372813955606072956693 : Rat) / (6435 * 2 ^ 520)), ((1911873159840338112586368659199962519742891774856717611816762494239826611508998210962628187427818685267593212604865970028979621027868257982193714827326887651563 : Rat) / (6435 * 2 ^ 520))⟩
def q11EdgeS002G038082E0AtanPositive : QI := ⟨((625287427094976080486648491191662769005726751597316782654135717528348311751504052636606539563203103195876486387909988057382168772844485176251646979934673917337274365917062401 : Rat) / (122737884521484375 * 2 ^ 520)), ((625287427095360262609673418062157057619647617278767351534346483531543003549743609137924536733969218856775574613089843237858137183265675573123082161622339021291680811995044607 : Rat) / (122737884521484375 * 2 ^ 520))⟩
def q11EdgeS002G038082E0AtanValue : QI := ⟨((407984019701 : Rat) / 274877906944), ((815968039403 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_74c9b208a226e429 : q11EdgeS002G038082E0AtanSeries.lo = N3.frac (1911873159820195905005156805649542744651128821322303939492790326002588179931089581965974603324065952243968774083697528896038422841088199206372813955606072956693) (((6435 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G038082E0AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_8c605230c0a83ca9 : q11EdgeS002G038082E0AtanSeries.hi = N3.frac (1911873159840338112586368659199962519742891774856717611816762494239826611508998210962628187427818685267593212604865970028979621027868257982193714827326887651563) (((6435 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G038082E0AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G038082E0AtanSeries_exact : atser q11EdgeS002G038082E0AtanRatio = q11EdgeS002G038082E0AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G038082E0AtanRatio q11EdgeS002G038082E0AtanDown q11EdgeS002G038082E0AtanUp q11EdgeS002G038082E0AtanH0 q11EdgeS002G038082E0AtanP6 q11EdgeS002G038082E0AtanSeries
    q11EdgeS002G038082E0AtanDown_exact q11EdgeS002G038082E0AtanUp_exact q11EdgeS002G038082E0AtanH0_exact q11EdgeS002G038082E0AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G038082E0AtanDown = N3.frac (95411155189) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G038082E0AtanUp = N3.frac (47705577595) (549755813888) := rfl
  have hBridge6 : q11EdgeS002G038082E0AtanH0 = N3.frac (1275019764021916836989488599208927316960196485738639123074593619435141381971809866427944727024224371450635441755512178712539) (((495 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_f3d88047c88cb740
  have hBridge7 : q11EdgeS002G038082E0AtanP6 = N3.frac (569101655721566316684609765107686352977249389203762424620337356627803011653167689403675105676262173245794259918962183803287759090321) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_6911281d7ee26942
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (95411155189 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 95411155189 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS002G038082E0AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt14 : (((495 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt15 : (95411155189 : Int) * (1275019764021916836989488599208927316960196485738639123074593619435141381971809866427944727024224371450635441755512178712539 : Int) * (((495 * 2 ^ 440 : Nat) : Int) : Int) = (121651108574137266131256112300869186872710698636741722665336922647035480915468277988957995436422513666832559185998743079321560749214871 : Int) * 1099511627776 * ((495 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G038082E0AtanDown * q11EdgeS002G038082E0AtanH0) = N3.frac (121651108574137266131256112300869186872710698636741722665336922647035480915468277988957995436422513666832559185998743079321560749214871) (((495 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (95411155189 : Int) * (569101655721566316684609765107686352977249389203762424620337356627803011653167689403675105676262173245794259918962183803287759090321 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (54298646392367213615350422266594299920649773659675637838137921938749350856961957857134596374613825005004879974693503482677830630990662398825669 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS002G038082E0AtanDown * q11EdgeS002G038082E0AtanP6) = N3.frac (54298646392367213615350422266594299920649773659675637838137921938749350856961957857134596374613825005004879974693503482677830630990662398825669) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (54298646392367213615350422266594299920649773659675637838137921938749350856961957857134596374613825005004879974693503482677830630990662398825669 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (54298646392367213615350422266594299920649773659675637838137921938749350856961957857134596374613825005004879974693503482677830630990662398825669 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS002G038082E0AtanDown * q11EdgeS002G038082E0AtanP6) / (13 : Rat)) = N3.frac (54298646392367213615350422266594299920649773659675637838137921938749350856961957857134596374613825005004879974693503482677830630990662398825669) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((495 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt32 : ((121651108574137266131256112300869186872710698636741722665336922647035480915468277988957995436422513666832559185998743079321560749214871 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (54298646392367213615350422266594299920649773659675637838137921938749350856961957857134596374613825005004879974693503482677830630990662398825669 : Int) * ((495 * 2 ^ 440 : Nat) : Int)) * (((6435 * 2 ^ 520 : Nat) : Int) : Int) = (1911873159820195905005156805649542744651128821322303939492790326002588179931089581965974603324065952243968774083697528896038422841088199206372813955606072956693 : Int) * ((495 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS002G038082E0AtanDown * q11EdgeS002G038082E0AtanH0) - ((q11EdgeS002G038082E0AtanDown * q11EdgeS002G038082E0AtanP6) / (13 : Rat))) = N3.frac (1911873159820195905005156805649542744651128821322303939492790326002588179931089581965974603324065952243968774083697528896038422841088199206372813955606072956693) (((6435 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((495 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt37 : ((121651108574137266131256112300869186872710698636741722665336922647035480915468277988957995436422513666832559185998743079321560749214871 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (54298646392367213615350422266594299920649773659675637838137921938749350856961957857134596374613825005004879974693503482677830630990662398825669 : Int) * ((495 * 2 ^ 440 : Nat) : Int)) * (((6435 * 2 ^ 520 : Nat) : Int) : Int) = (1911873159820249660665085249191021941569172749679225382768713404884047936473808943823322995662344515494379641770452483727213369409536050258697494711380910369003 : Int) * ((495 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS002G038082E0AtanDown * q11EdgeS002G038082E0AtanH0) + ((q11EdgeS002G038082E0AtanDown * q11EdgeS002G038082E0AtanP6) / (13 : Rat))) = N3.frac (1911873159820249660665085249191021941569172749679225382768713404884047936473808943823322995662344515494379641770452483727213369409536050258697494711380910369003) (((6435 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((47705577595 : Int) * 1099511627776 - (95411155189 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS002G038082E0AtanUp - q11EdgeS002G038082E0AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt47 : ((1911873159820249660665085249191021941569172749679225382768713404884047936473808943823322995662344515494379641770452483727213369409536050258697494711380910369003 : Int) * 1099511627776 + (1 : Int) * ((6435 * 2 ^ 520 : Nat) : Int)) * (((6435 * 2 ^ 520 : Nat) : Int) : Int) = (1911873159840338112586368659199962519742891774856717611816762494239826611508998210962628187427818685267593212604865970028979621027868257982193714827326887651563 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS002G038082E0AtanDown * q11EdgeS002G038082E0AtanH0) + ((q11EdgeS002G038082E0AtanDown * q11EdgeS002G038082E0AtanP6) / (13 : Rat))) + (q11EdgeS002G038082E0AtanUp - q11EdgeS002G038082E0AtanDown)) = N3.frac (1911873159840338112586368659199962519742891774856717611816762494239826611508998210962628187427818685267593212604865970028979621027868257982193714827326887651563) (((6435 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS002G038082E0AtanSeries.lo = N3.frac (1911873159820195905005156805649542744651128821322303939492790326002588179931089581965974603324065952243968774083697528896038422841088199206372813955606072956693) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_74c9b208a226e429
  have hBridge52 : q11EdgeS002G038082E0AtanSeries.hi = N3.frac (1911873159840338112586368659199962519742891774856717611816762494239826611508998210962628187427818685267593212604865970028979621027868257982193714827326887651563) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8c605230c0a83ca9
  have hInt53 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt54 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt55 : (1911873159820195905005156805649542744651128821322303939492790326002588179931089581965974603324065952243968774083697528896038422841088199206372813955606072956693 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) = (1911873159820195905005156805649542744651128821322303939492790326002588179931089581965974603324065952243968774083697528896038422841088199206372813955606072956693 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS002G038082E0AtanDown * q11EdgeS002G038082E0AtanH0) - ((q11EdgeS002G038082E0AtanDown * q11EdgeS002G038082E0AtanP6) / (13 : Rat))) = q11EdgeS002G038082E0AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt58 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt59 : (1911873159840338112586368659199962519742891774856717611816762494239826611508998210962628187427818685267593212604865970028979621027868257982193714827326887651563 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) = (1911873159840338112586368659199962519742891774856717611816762494239826611508998210962628187427818685267593212604865970028979621027868257982193714827326887651563 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS002G038082E0AtanDown * q11EdgeS002G038082E0AtanH0) + ((q11EdgeS002G038082E0AtanDown * q11EdgeS002G038082E0AtanP6) / (13 : Rat))) + (q11EdgeS002G038082E0AtanUp - q11EdgeS002G038082E0AtanDown)) = q11EdgeS002G038082E0AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_cafe197d8276e3db : q11EdgeS002G038082E0AtanShifted.lo = N3.frac (1911873159820195905005156805649542744651128821322303939492790326002588179931089581965974603324065952243968774083697528896038422841088199206372813955606072956693) (((6435 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G038082E0AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_fbec850cb1c62251 : q11EdgeS002G038082E0AtanShifted.hi = N3.frac (1911873159840338112586368659199962519742891774856717611816762494239826611508998210962628187427818685267593212604865970028979621027868257982193714827326887651563) (((6435 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G038082E0AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G038082E0AtanShifted_exact : atanS q11EdgeS002G038082E0AtanReduced = q11EdgeS002G038082E0AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G038082E0AtanReduced q11EdgeS002G038082E0AtanRatio q11EdgeS002G038082E0AtanIndex q11EdgeS002G038082E0AtanSeries q11EdgeS002G038082E0AtanShifted
    q11EdgeS002G038082E0AtanIndex_exact q11EdgeS002G038082E0AtanRatio_exact q11EdgeS002G038082E0AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G038082E0AtanSeries.lo = N3.frac (1911873159820195905005156805649542744651128821322303939492790326002588179931089581965974603324065952243968774083697528896038422841088199206372813955606072956693) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_74c9b208a226e429
  have hBridge5 : q11EdgeS002G038082E0AtanSeries.hi = N3.frac (1911873159840338112586368659199962519742891774856717611816762494239826611508998210962628187427818685267593212604865970028979621027868257982193714827326887651563) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8c605230c0a83ca9
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt8 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt9 : ((0 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) + (1911873159820195905005156805649542744651128821322303939492790326002588179931089581965974603324065952243968774083697528896038422841088199206372813955606072956693 : Int) * 1) * (((6435 * 2 ^ 520 : Nat) : Int) : Int) = (1911873159820195905005156805649542744651128821322303939492790326002588179931089581965974603324065952243968774083697528896038422841088199206372813955606072956693 : Int) * 1 * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS002G038082E0AtanSeries.lo) = N3.frac (1911873159820195905005156805649542744651128821322303939492790326002588179931089581965974603324065952243968774083697528896038422841088199206372813955606072956693) (((6435 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt13 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt14 : ((0 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) + (1911873159840338112586368659199962519742891774856717611816762494239826611508998210962628187427818685267593212604865970028979621027868257982193714827326887651563 : Int) * 1) * (((6435 * 2 ^ 520 : Nat) : Int) : Int) = (1911873159840338112586368659199962519742891774856717611816762494239826611508998210962628187427818685267593212604865970028979621027868257982193714827326887651563 : Int) * 1 * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS002G038082E0AtanSeries.hi) = N3.frac (1911873159840338112586368659199962519742891774856717611816762494239826611508998210962628187427818685267593212604865970028979621027868257982193714827326887651563) (((6435 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS002G038082E0AtanShifted.lo = N3.frac (1911873159820195905005156805649542744651128821322303939492790326002588179931089581965974603324065952243968774083697528896038422841088199206372813955606072956693) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_cafe197d8276e3db
  have hBridge17 : q11EdgeS002G038082E0AtanShifted.hi = N3.frac (1911873159840338112586368659199962519742891774856717611816762494239826611508998210962628187427818685267593212604865970028979621027868257982193714827326887651563) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_fbec850cb1c62251
  have hInt18 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt19 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt20 : (1911873159820195905005156805649542744651128821322303939492790326002588179931089581965974603324065952243968774083697528896038422841088199206372813955606072956693 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) = (1911873159820195905005156805649542744651128821322303939492790326002588179931089581965974603324065952243968774083697528896038422841088199206372813955606072956693 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS002G038082E0AtanSeries.lo) = q11EdgeS002G038082E0AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt23 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt24 : (1911873159840338112586368659199962519742891774856717611816762494239826611508998210962628187427818685267593212604865970028979621027868257982193714827326887651563 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) = (1911873159840338112586368659199962519742891774856717611816762494239826611508998210962628187427818685267593212604865970028979621027868257982193714827326887651563 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS002G038082E0AtanSeries.hi) = q11EdgeS002G038082E0AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS002G038082E0AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_19bd21f66cbbf289 : q11EdgeS002G038082E0AtanPositive.lo = N3.frac (625287427094976080486648491191662769005726751597316782654135717528348311751504052636606539563203103195876486387909988057382168772844485176251646979934673917337274365917062401) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G038082E0AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_eda64e57f31ef417 : q11EdgeS002G038082E0AtanPositive.hi = N3.frac (625287427095360262609673418062157057619647617278767351534346483531543003549743609137924536733969218856775574613089843237858137183265675573123082161622339021291680811995044607) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G038082E0AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G038082E0AtanPositive_exact : atanP q11EdgeS002G038082E0AtanMagnitude = q11EdgeS002G038082E0AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G038082E0AtanMagnitude q11EdgeS002G038082E0AtanReduced q11EdgeS002G038082E0AtanShifted q11EdgeS002G038082E0AtanPositive
    q11EdgeS002G038082E0AtanReduced_exact q11EdgeS002G038082E0AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G038082E0AtanMagnitude = N3.frac (3006440473248948785809) (260886698525000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (260886698525000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 260886698524999999999 rfl
  have hInt7 : (1 : Int) * 260886698525000000000 < (3006440473248948785809 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2745553774723948785808 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G038082E0AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G038082E0AtanShifted.lo = N3.frac (1911873159820195905005156805649542744651128821322303939492790326002588179931089581965974603324065952243968774083697528896038422841088199206372813955606072956693) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_cafe197d8276e3db
  have hBridge24 : q11EdgeS002G038082E0AtanShifted.hi = N3.frac (1911873159840338112586368659199962519742891774856717611816762494239826611508998210962628187427818685267593212604865970028979621027868257982193714827326887651563) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_fbec850cb1c62251
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt32 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt33 : ((157079632679489661923 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) - (1911873159840338112586368659199962519742891774856717611816762494239826611508998210962628187427818685267593212604865970028979621027868257982193714827326887651563 : Int) * 100000000000000000000) * (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) = (625287427094976080486648491191662769005726751597316782654135717528348311751504052636606539563203103195876486387909988057382168772844485176251646979934673917337274365917062401 : Int) * 100000000000000000000 * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G038082E0AtanShifted.hi) = N3.frac (625287427094976080486648491191662769005726751597316782654135717528348311751504052636606539563203103195876486387909988057382168772844485176251646979934673917337274365917062401) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt42 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt43 : ((314159265358979323847 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) - (1911873159820195905005156805649542744651128821322303939492790326002588179931089581965974603324065952243968774083697528896038422841088199206372813955606072956693 : Int) * 200000000000000000000) * (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) = (625287427095360262609673418062157057619647617278767351534346483531543003549743609137924536733969218856775574613089843237858137183265675573123082161622339021291680811995044607 : Int) * 200000000000000000000 * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G038082E0AtanShifted.lo) = N3.frac (625287427095360262609673418062157057619647617278767351534346483531543003549743609137924536733969218856775574613089843237858137183265675573123082161622339021291680811995044607) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G038082E0AtanPositive.lo = N3.frac (625287427094976080486648491191662769005726751597316782654135717528348311751504052636606539563203103195876486387909988057382168772844485176251646979934673917337274365917062401) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_19bd21f66cbbf289
  have hBridge46 : q11EdgeS002G038082E0AtanPositive.hi = N3.frac (625287427095360262609673418062157057619647617278767351534346483531543003549743609137924536733969218856775574613089843237858137183265675573123082161622339021291680811995044607) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_eda64e57f31ef417
  have hInt47 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt48 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt49 : (625287427094976080486648491191662769005726751597316782654135717528348311751504052636606539563203103195876486387909988057382168772844485176251646979934673917337274365917062401 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) = (625287427094976080486648491191662769005726751597316782654135717528348311751504052636606539563203103195876486387909988057382168772844485176251646979934673917337274365917062401 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G038082E0AtanShifted.hi) = q11EdgeS002G038082E0AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt52 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt53 : (625287427095360262609673418062157057619647617278767351534346483531543003549743609137924536733969218856775574613089843237858137183265675573123082161622339021291680811995044607 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) = (625287427095360262609673418062157057619647617278767351534346483531543003549743609137924536733969218856775574613089843237858137183265675573123082161622339021291680811995044607 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G038082E0AtanShifted.lo) = q11EdgeS002G038082E0AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G038082E0AtanValue_exact : atanI q11EdgeS002G038082E0AtanArgument = q11EdgeS002G038082E0AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G038082E0AtanArgument q11EdgeS002G038082E0AtanMagnitude q11EdgeS002G038082E0AtanPositive q11EdgeS002G038082E0AtanValue
    q11EdgeS002G038082E0AtanMagnitude_exact q11EdgeS002G038082E0AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G038082E0AtanArgument = N3.frac (3006440473248948785809) (260886698525000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (260886698525000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 260886698524999999999 rfl
  have hInt7 : (0 : Int) * 260886698525000000000 ≤ (3006440473248948785809 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3006440473248948785809 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G038082E0AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G038082E0AtanPositive.lo = N3.frac (625287427094976080486648491191662769005726751597316782654135717528348311751504052636606539563203103195876486387909988057382168772844485176251646979934673917337274365917062401) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_19bd21f66cbbf289
  have hBridge10 : q11EdgeS002G038082E0AtanPositive.hi = N3.frac (625287427095360262609673418062157057619647617278767351534346483531543003549743609137924536733969218856775574613089843237858137183265675573123082161622339021291680811995044607) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_eda64e57f31ef417
  have hInt11 : 0 < ((122737884521484375 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt12 : (1631936078804 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) ≤ (625287427094976080486648491191662769005726751597316782654135717528348311751504052636606539563203103195876486387909988057382168772844485176251646979934673917337274365917062401 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 317796698294377521973465130465824830458336012815518497839327705365806581535061196264725341207546572148489457984517715365913551199125102038228077516999680868587535535676850176 rfl
  have hInt13 : (625287427094976080486648491191662769005726751597316782654135717528348311751504052636606539563203103195876486387909988057382168772844485176251646979934673917337274365917062401 : Int) * 1099511627776 < ((1631936078804 : Int)+1) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 103488672941855936697232383515887180431945818510223940567171893708165838062220418948751519674797292876829658262699265772972709718330348047735303983753010331412464464323149823 rfl
  have hBridge14 : (rdn q11EdgeS002G038082E0AtanPositive.lo) = N3.frac (1631936078804) 1099511627776 := root129_rdn_cert (1631936078804 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((122737884521484375 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt16 : ((1631936078806 : Int)-1) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) < (625287427095360262609673418062157057619647617278767351534346483531543003549743609137924536733969218856775574613089843237858137183265675573123082161622339021291680811995044607 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 318924038507720895703304436087386658630824659851524941565265301616845501894254139684462951625045237264907741586379015619185585309400806366943661285908675683696921888300204031 rfl
  have hInt17 : (625287427095360262609673418062157057619647617278767351534346483531543003549743609137924536733969218856775574613089843237858137183265675573123082161622339021291680811995044607 : Int) * 1099511627776 ≤ (1631936078806 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 102361332728512562967393077894325352259457171474217496841234297457126917703027475529013909257298627760411374660837965519700675608054643719019720214844015516303078111699795968 rfl
  have hBridge18 : (rup q11EdgeS002G038082E0AtanPositive.hi) = N3.frac (1631936078806) 1099511627776 := root129_rup_cert (1631936078806 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G038082E0AtanValue.lo = N3.frac (407984019701) (274877906944) := rfl
  have hBridge20 : q11EdgeS002G038082E0AtanValue.hi = N3.frac (815968039403) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1631936078804 : Int) * 274877906944 = (407984019701 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G038082E0AtanPositive.lo) = q11EdgeS002G038082E0AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1631936078806 : Int) * 549755813888 = (815968039403 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G038082E0AtanPositive.hi) = q11EdgeS002G038082E0AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G038082E0 : EV := ⟨⟨((619016453 : Rat) / 137438953472), ((4952131993 : Rat) / 1099511627776)⟩, ⟨((1919949821691 : Rat) / 2199023255552), ((1919949821999 : Rat) / 2199023255552)⟩, ⟨((407984019701 : Rat) / 274877906944), ((815968039403 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS002G038082E0AtU_exact : edge q11EdgeS002G038082E0U q11EdgeS002G038082Y = q11EdgeS002G038082E0 := by
  refine q11Edge082_exact q11EdgeS002G038082E0U q11EdgeS002G038082Y q11EdgeS002G038082E0LogArgument q11EdgeS002G038082E0AtanArgument q11EdgeS002G038082E0LogValue q11EdgeS002G038082E0AtanValue q11EdgeS002G038082E0
    q11EdgeS002G038082E0LogArgument_exact q11EdgeS002G038082E0AtanArgument_exact q11EdgeS002G038082E0LogValue_exact q11EdgeS002G038082E0AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G038082E0U = N3.frac (3006440473248948785809) (1260383001005667205000) := rfl
  have hBridge5 : q11EdgeS002G038082Y = N3.frac (52177339705000000) (252076600201133441) := rfl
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
  have hInt17 : 0 < (1260383001005667205000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1260383001005667204999 rfl
  have hInt18 : (0 : Int) * 1260383001005667205000 ≤ (3006440473248948785809 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3006440473248948785809 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G038082E0U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (252076600201133441 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 252076600201133440 rfl
  have hInt22 : (0 : Int) * 252076600201133441 ≤ (52177339705000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 52177339705000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G038082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G038082E0LogValue.lo = N3.frac (1919949821691) (1099511627776) := rfl
  have hBridge25 : q11EdgeS002G038082E0LogValue.hi = N3.frac (1919949821999) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1919949821691 : Int) * (2199023255552 : Int) = (1919949821691 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G038082E0LogValue.lo) = N3.frac (1919949821691) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1919949821999 : Int) * (2199023255552 : Int) = (1919949821999 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G038082E0LogValue.hi) = N3.frac (1919949821999) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G038082E0AtanValue.lo = N3.frac (407984019701) (274877906944) := rfl
  have hBridge37 : q11EdgeS002G038082E0AtanValue.hi = N3.frac (815968039403) (549755813888) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1919949821691 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-279073433861 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G038082E0LogValue.lo) - (1 : Rat)) = N3.frac (-279073433861) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1260383001005667205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (2771611530113881987140980572160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3006440473248948785809 : Int) * (-279073433861 : Int) * (2771611530113881987140980572160000 : Int) = (-839017666568274048764244216878549 : Int) * 1260383001005667205000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS002G038082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G038082E0LogValue.lo) - (1 : Rat))) = N3.frac (-839017666568274048764244216878549) (2771611530113881987140980572160000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (252076600201133441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (1082660753950735151226945536 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (52177339705000000 : Int) * (407984019701 : Int) * (1082660753950735151226945536 : Int) = (332617512346101398878203125 : Int) * 252076600201133441 * 274877906944 := rfl
  have hBridge52 : (q11EdgeS002G038082Y * q11EdgeS002G038082E0AtanValue.lo) = N3.frac (332617512346101398878203125) (1082660753950735151226945536) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (2771611530113881987140980572160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (1082660753950735151226945536 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (2771611530113881987140980572160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-839017666568274048764244216878549 : Int) * 1082660753950735151226945536 + (332617512346101398878203125 : Int) * 2771611530113881987140980572160000) * (2771611530113881987140980572160000 : Int) = (12483165037745532363955783121451 : Int) * 2771611530113881987140980572160000 * 1082660753950735151226945536 := rfl
  have hBridge57 : ((q11EdgeS002G038082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G038082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS002G038082Y * q11EdgeS002G038082E0AtanValue.lo)) = N3.frac (12483165037745532363955783121451) (2771611530113881987140980572160000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1919949821999 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-279073433553 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G038082E0LogValue.hi) - (1 : Rat)) = N3.frac (-279073433553) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (1260383001005667205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (2771611530113881987140980572160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (3006440473248948785809 : Int) * (-279073433553 : Int) * (2771611530113881987140980572160000 : Int) = (-839017665642290383003567990849377 : Int) * 1260383001005667205000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS002G038082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G038082E0LogValue.hi) - (1 : Rat))) = N3.frac (-839017665642290383003567990849377) (2771611530113881987140980572160000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (252076600201133441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (2165321507901470302453891072 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (52177339705000000 : Int) * (815968039403 : Int) * (2165321507901470302453891072 : Int) = (665235024693018068689296875 : Int) * 252076600201133441 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS002G038082Y * q11EdgeS002G038082E0AtanValue.hi) = N3.frac (665235024693018068689296875) (2165321507901470302453891072) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (2771611530113881987140980572160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (2165321507901470302453891072 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (2771611530113881987140980572160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-839017665642290383003567990849377 : Int) * 2165321507901470302453891072 + (665235024693018068689296875 : Int) * 2771611530113881987140980572160000) * (2771611530113881987140980572160000 : Int) = (12483165964772744918732009150623 : Int) * 2771611530113881987140980572160000 * 2165321507901470302453891072 := rfl
  have hBridge77 : ((q11EdgeS002G038082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G038082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS002G038082Y * q11EdgeS002G038082E0AtanValue.hi)) = N3.frac (12483165964772744918732009150623) (2771611530113881987140980572160000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (2771611530113881987140980572160000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (4952131624 : Int) * 2771611530113881987140980572160000 ≤ (12483165037745532363955783121451 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2728059460839901132592265325182976 rfl
  have hInt80 : (12483165037745532363955783121451 : Int) * 1099511627776 < ((4952131624 : Int)+1) * 2771611530113881987140980572160000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 43552069273980854548715246977023 rfl
  have hBridge81 : (rdn ((q11EdgeS002G038082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G038082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS002G038082Y * q11EdgeS002G038082E0AtanValue.lo))) = N3.frac (4952131624) 1099511627776 := root129_rdn_cert (4952131624 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (2771611530113881987140980572160000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((4952131993 : Int)-1) * 2771611530113881987140980572160000 < (12483165964772744918732009150623 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2052215847681281709472421351784447 rfl
  have hInt84 : (12483165964772744918732009150623 : Int) * 1099511627776 ≤ (4952131993 : Int) * 2771611530113881987140980572160000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 719395682432600277668559220375552 rfl
  have hBridge85 : (rup ((q11EdgeS002G038082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G038082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS002G038082Y * q11EdgeS002G038082E0AtanValue.hi))) = N3.frac (4952131993) 1099511627776 := root129_rup_cert (4952131993 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G038082E0.g.lo = N3.frac (619016453) (137438953472) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (4952131624 : Int) * 137438953472 = (619016453 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G038082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G038082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS002G038082Y * q11EdgeS002G038082E0AtanValue.lo))) = q11EdgeS002G038082E0.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G038082E0.g.hi = N3.frac (4952131993) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (4952131993 : Int) * 1099511627776 = (4952131993 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G038082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G038082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS002G038082Y * q11EdgeS002G038082E0AtanValue.hi))) = q11EdgeS002G038082E0.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G038082E0.l.lo = N3.frac (1919949821691) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1919949821691 : Int) * 2199023255552 = (1919949821691 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G038082E0LogValue.lo) = q11EdgeS002G038082E0.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G038082E0.l.hi = N3.frac (1919949821999) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1919949821999 : Int) * 2199023255552 = (1919949821999 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G038082E0LogValue.hi) = q11EdgeS002G038082E0.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G038082E0.a.lo = N3.frac (407984019701) (274877906944) := rfl
  have hInt107 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (407984019701 : Int) * 274877906944 = (407984019701 : Int) * 274877906944 := rfl
  have hBridge110 : q11EdgeS002G038082E0AtanValue.lo = q11EdgeS002G038082E0.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G038082E0.a.hi = N3.frac (815968039403) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (815968039403 : Int) * 549755813888 = (815968039403 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS002G038082E0AtanValue.hi = q11EdgeS002G038082E0.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G038082E0_exact : edge (q11EdgeS002G038082X) q11EdgeS002G038082Y = q11EdgeS002G038082E0 := by
  rw [q11EdgeS002G038082E0U_exact]
  exact q11EdgeS002G038082E0AtU_exact

end Li2Lean.P0.Q11Data
end
