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
def q11EdgeS002G038082F00U : Rat := ((3636631973751782388309 : Rat) / 1260383001005667205000)
def q11EdgeS002G038082F00LogArgument : Rat := ((13293153981981058706866423366685584059879481 : Rat) / 1588565309224051698690396527212512025000000)
def q11EdgeS002G038082F00AtanArgument : Rat := ((3636631973751782388309 : Rat) / 260886698525000000000)
theorem q11EdgeS002G038082F00U_exact : q11EdgeS002G038082X + frequencyEdge 0 = q11EdgeS002G038082F00U := by
  have hBridge1 : q11EdgeS002G038082X = N3.frac (3006440473248948785809) (1260383001005667205000) := rfl
  have hBridge2 : frequencyEdge 0 = N3.frac (1) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, Nat.cast_one, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1260383001005667205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1260383001005667205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((3006440473248948785809 : Int) * 2 + (1 : Int) * 1260383001005667205000) * (1260383001005667205000 : Int) = (3636631973751782388309 : Int) * 1260383001005667205000 * 2 := rfl
  have hBridge7 : (q11EdgeS002G038082X + frequencyEdge 0) = N3.frac (3636631973751782388309) (1260383001005667205000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS002G038082F00U = N3.frac (3636631973751782388309) (1260383001005667205000) := rfl
  have hInt9 : (1260383001005667205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1260383001005667205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (3636631973751782388309 : Int) * 1260383001005667205000 = (3636631973751782388309 : Int) * 1260383001005667205000 := rfl
  have hBridge12 : (q11EdgeS002G038082X + frequencyEdge 0) = q11EdgeS002G038082F00U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS002G038082F00LogArgument_exact : q11EdgeS002G038082F00U ^ 2 + q11EdgeS002G038082Y ^ 2 = q11EdgeS002G038082F00LogArgument := by
  have hBridge1 : q11EdgeS002G038082F00U = N3.frac (3636631973751782388309) (1260383001005667205000) := rfl
  have hInt2 : (1260383001005667205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1260383001005667205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1588565309224051698690396527212512025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (3636631973751782388309 : Int) * (3636631973751782388309 : Int) * (1588565309224051698690396527212512025000000 : Int) = (13225092112513784469690798366685584059879481 : Int) * 1260383001005667205000 * 1260383001005667205000 := rfl
  have hBridge6 : (q11EdgeS002G038082F00U * q11EdgeS002G038082F00U) = N3.frac (13225092112513784469690798366685584059879481) (1588565309224051698690396527212512025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G038082F00U ^ 2) = (q11EdgeS002G038082F00U * q11EdgeS002G038082F00U) := pow_two q11EdgeS002G038082F00U
  have hBridge8 : (q11EdgeS002G038082F00U ^ 2) = N3.frac (13225092112513784469690798366685584059879481) (1588565309224051698690396527212512025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((13225092112513784469690798366685584059879481 : Int) * 63542612368962067947615861088500481 + (2722474778690969487025000000000000 : Int) * 1588565309224051698690396527212512025000000) * (1588565309224051698690396527212512025000000 : Int) = (13293153981981058706866423366685584059879481 : Int) * 1588565309224051698690396527212512025000000 * 63542612368962067947615861088500481 := rfl
  have hBridge21 : ((q11EdgeS002G038082F00U ^ 2) + (q11EdgeS002G038082Y ^ 2)) = N3.frac (13293153981981058706866423366685584059879481) (1588565309224051698690396527212512025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G038082F00LogArgument = N3.frac (13293153981981058706866423366685584059879481) (1588565309224051698690396527212512025000000) := rfl
  have hInt23 : (1588565309224051698690396527212512025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1588565309224051698690396527212512025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (13293153981981058706866423366685584059879481 : Int) * 1588565309224051698690396527212512025000000 = (13293153981981058706866423366685584059879481 : Int) * 1588565309224051698690396527212512025000000 := rfl
  have hBridge26 : ((q11EdgeS002G038082F00U ^ 2) + (q11EdgeS002G038082Y ^ 2)) = q11EdgeS002G038082F00LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G038082F00AtanArgument_exact : q11EdgeS002G038082F00U / q11EdgeS002G038082Y = q11EdgeS002G038082F00AtanArgument := by
  have hBridge1 : q11EdgeS002G038082F00U = N3.frac (3636631973751782388309) (1260383001005667205000) := rfl
  have hBridge2 : q11EdgeS002G038082Y = N3.frac (52177339705000000) (252076600201133441) := rfl
  have hInt3 : (1260383001005667205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (252076600201133441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (260886698525000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (52177339705000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (3636631973751782388309 : Int) * 252076600201133441 * (260886698525000000000 : Int) = (3636631973751782388309 : Int) * 1260383001005667205000 * (52177339705000000 : Int) := rfl
  have hBridge8 : (q11EdgeS002G038082F00U / q11EdgeS002G038082Y) = N3.frac (3636631973751782388309) (260886698525000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G038082F00AtanArgument = N3.frac (3636631973751782388309) (260886698525000000000) := rfl
  have hInt10 : (260886698525000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (260886698525000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3636631973751782388309 : Int) * 260886698525000000000 = (3636631973751782388309 : Int) * 260886698525000000000 := rfl
  have hBridge13 : (q11EdgeS002G038082F00U / q11EdgeS002G038082Y) = q11EdgeS002G038082F00AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G038082F00LogK : Int := 3
def q11EdgeS002G038082F00LogDown : Rat := ((1150092577885 : Rat) / 1099511627776)
def q11EdgeS002G038082F00LogUp : Rat := ((575046288943 : Rat) / 549755813888)
def q11EdgeS002G038082F00LogY : Rat := ((50580950109 : Rat) / 2249604205661)
theorem q11EdgeS002G038082F00LogK_exact : logRed q11EdgeS002G038082F00LogArgument = q11EdgeS002G038082F00LogK := by
  have hBridge1 : q11EdgeS002G038082F00LogArgument = N3.frac (13293153981981058706866423366685584059879481) (1588565309224051698690396527212512025000000) := rfl
  have hInt2 : (1588565309224051698690396527212512025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (791658858086193898737887136964825553158921 : Int) * 13293153981981058706866423366685584059879481 + (-6624620996463425032719978856461984092908404 : Int) * 1588565309224051698690396527212512025000000 = 1 := rfl
  have hBridge4 : q11EdgeS002G038082F00LogArgument.num = (13293153981981058706866423366685584059879481 : Int) ∧ q11EdgeS002G038082F00LogArgument.den = (1588565309224051698690396527212512025000000 : Nat) := N3.canonical hInt2 (791658858086193898737887136964825553158921) (-6624620996463425032719978856461984092908404) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 143 ≤ 13293153981981058706866423366685584059879481 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (13293153981981058706866423366685584059879481 : Nat) < 2 ^ (143 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 13293153981981058706866423366685584059879481 = 143 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 140 ≤ 1588565309224051698690396527212512025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (1588565309224051698690396527212512025000000 : Nat) < 2 ^ (140 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 1588565309224051698690396527212512025000000 = 140 := N3.log2 hInt8 hInt9
  have hBridge11 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt12 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt13 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge14 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (3 : Int) = (8 : Rat) := hBridge14
  have hBridge16 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge15.trans hBridge11
  have hInt17 : (1588565309224051698690396527212512025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (12708522473792413589523172217700096200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (13293153981981058706866423366685584059879481 : Int) * 1 * (12708522473792413589523172217700096200000000 : Int) = (13293153981981058706866423366685584059879481 : Int) * 1588565309224051698690396527212512025000000 * (8 : Int) := rfl
  have hBridge22 : (q11EdgeS002G038082F00LogArgument / pow2z (3 : Int)) = N3.frac (13293153981981058706866423366685584059879481) (12708522473792413589523172217700096200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (12708522473792413589523172217700096200000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12708522473792413589523172217700096199999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (13293153981981058706866423366685584059879481 : Int) * 3 ≤ (4 : Int) * 12708522473792413589523172217700096200000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10954627949226478237493418770743632620361557 rfl
  have hBridge42 : (q11EdgeS002G038082F00LogArgument / pow2z (3 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (12708522473792413589523172217700096200000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12708522473792413589523172217700096199999999 rfl
  have hInt45 : (2 : Int) * 12708522473792413589523172217700096200000000 ≤ (13293153981981058706866423366685584059879481 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 14462416998358348941552925664656559779638443 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS002G038082F00LogArgument / pow2z (3 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (143 : Int) - 140 = 3 := rfl
  have he : (Nat.log2 q11EdgeS002G038082F00LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G038082F00LogArgument.den : Int) = 3 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 13293153981981058706866423366685584059879481 : Int) - (Nat.log2 1588565309224051698690396527212512025000000 : Int)) = 3
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS002G038082F00LogArgument (3) he hBridge42 hBridge46
theorem q11EdgeS002G038082F00LogDown_exact : rdn (q11EdgeS002G038082F00LogArgument / pow2z q11EdgeS002G038082F00LogK) = q11EdgeS002G038082F00LogDown := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G038082F00LogK = pow2z (3 : Int) := by simp only [q11EdgeS002G038082F00LogK]
  have hBridge8 : pow2z q11EdgeS002G038082F00LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G038082F00LogArgument = N3.frac (13293153981981058706866423366685584059879481) (1588565309224051698690396527212512025000000) := rfl
  have hInt10 : (1588565309224051698690396527212512025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (12708522473792413589523172217700096200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (13293153981981058706866423366685584059879481 : Int) * 1 * (12708522473792413589523172217700096200000000 : Int) = (13293153981981058706866423366685584059879481 : Int) * 1588565309224051698690396527212512025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS002G038082F00LogArgument / pow2z q11EdgeS002G038082F00LogK) = N3.frac (13293153981981058706866423366685584059879481) (12708522473792413589523172217700096200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (12708522473792413589523172217700096200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1150092577885 : Int) * 12708522473792413589523172217700096200000000 ≤ (13293153981981058706866423366685584059879481 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 11635734455707420306112595200874271692064256 rfl
  have hInt18 : (13293153981981058706866423366685584059879481 : Int) * 1099511627776 < ((1150092577885 : Int)+1) * 12708522473792413589523172217700096200000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1072788018084993283410577016825824507935743 rfl
  have hBridge19 : (rdn (q11EdgeS002G038082F00LogArgument / pow2z q11EdgeS002G038082F00LogK)) = N3.frac (1150092577885) 1099511627776 := root129_rdn_cert (1150092577885 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G038082F00LogDown = N3.frac (1150092577885) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1150092577885 : Int) * 1099511627776 = (1150092577885 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS002G038082F00LogArgument / pow2z q11EdgeS002G038082F00LogK)) = q11EdgeS002G038082F00LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G038082F00LogUp_exact : rup (q11EdgeS002G038082F00LogArgument / pow2z q11EdgeS002G038082F00LogK) = q11EdgeS002G038082F00LogUp := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G038082F00LogK = pow2z (3 : Int) := by simp only [q11EdgeS002G038082F00LogK]
  have hBridge8 : pow2z q11EdgeS002G038082F00LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G038082F00LogArgument = N3.frac (13293153981981058706866423366685584059879481) (1588565309224051698690396527212512025000000) := rfl
  have hInt10 : (1588565309224051698690396527212512025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (12708522473792413589523172217700096200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (13293153981981058706866423366685584059879481 : Int) * 1 * (12708522473792413589523172217700096200000000 : Int) = (13293153981981058706866423366685584059879481 : Int) * 1588565309224051698690396527212512025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS002G038082F00LogArgument / pow2z q11EdgeS002G038082F00LogK) = N3.frac (13293153981981058706866423366685584059879481) (12708522473792413589523172217700096200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (12708522473792413589523172217700096200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1150092577886 : Int)-1) * 12708522473792413589523172217700096200000000 < (13293153981981058706866423366685584059879481 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11635734455707420306112595200874271692064255 rfl
  have hInt18 : (13293153981981058706866423366685584059879481 : Int) * 1099511627776 ≤ (1150092577886 : Int) * 12708522473792413589523172217700096200000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1072788018084993283410577016825824507935744 rfl
  have hBridge19 : (rup (q11EdgeS002G038082F00LogArgument / pow2z q11EdgeS002G038082F00LogK)) = N3.frac (1150092577886) 1099511627776 := root129_rup_cert (1150092577886 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G038082F00LogUp = N3.frac (575046288943) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1150092577886 : Int) * 549755813888 = (575046288943 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS002G038082F00LogArgument / pow2z q11EdgeS002G038082F00LogK)) = q11EdgeS002G038082F00LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G038082F00LogY_exact : logCoordinate q11EdgeS002G038082F00LogDown = q11EdgeS002G038082F00LogY := by
  have hBridge1 : q11EdgeS002G038082F00LogDown = N3.frac (1150092577885) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1150092577885 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (50580950109 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS002G038082F00LogDown - (1 : Rat)) = N3.frac (50580950109) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1150092577885 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2249604205661 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS002G038082F00LogDown + (1 : Rat)) = N3.frac (2249604205661) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2249604205661 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2249604205661 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (50580950109 : Int) * 1099511627776 * (2249604205661 : Int) = (50580950109 : Int) * 1099511627776 * (2249604205661 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G038082F00LogDown - (1 : Rat)) / (q11EdgeS002G038082F00LogDown + (1 : Rat))) = N3.frac (50580950109) (2249604205661) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G038082F00LogDown = ((q11EdgeS002G038082F00LogDown - (1 : Rat)) / (q11EdgeS002G038082F00LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G038082F00LogDown = N3.frac (50580950109) (2249604205661) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G038082F00LogY = N3.frac (50580950109) (2249604205661) := rfl
  have hInt23 : (2249604205661 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2249604205661 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (50580950109 : Int) * 2249604205661 = (50580950109 : Int) * 2249604205661 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G038082F00LogDown = q11EdgeS002G038082F00LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G038082F00LogH0 : Rat := ((1278189023167106427490101090807512548330961588563320675583319762867792466055057140485143095492595488672251731945040248958710252 : Rat) / 1277973599148086855579902713058832462927754756552642985076265429122377882426175826625879201650741083756039198533517660131761385)
def q11EdgeS002G038082F00LogH1 : Rat := ((252604691951086384048462741444719697036346678148299739840759395461921892604044355094946473081630989121 : Rat) / 757584196084715276664182076303785496783220752741632412214257148805089855983346723265314190874476883555)
def q11EdgeS002G038082F00LogH2 : Rat := ((9983533419706381844304740920465963263425373666939060238941035992761518771552 : Rat) / 49899640992402674402118259287480026264332386254945697507936219699925059864985)
def q11EdgeS002G038082F00LogH3 : Rat := ((281830472855443580865766078396078797210402378419431 : Rat) / 1972037577372248017700315370734342226803605711278557)
def q11EdgeS002G038082F00LogH4 : Rat := ((55690935796029608952923060 : Rat) / 501011189130638219660245179)
def q11EdgeS002G038082F00LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G038082F00LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G038082F00LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G038082F00LogP1 : Rat := ((2558432513929147111881 : Rat) / 5060719082127658784446921)
def q11EdgeS002G038082F00LogP2 : Rat := ((6545576928329815530656112329422803531358161 : Rat) / 25610877628211013216887212606939509439007866380241)
def q11EdgeS002G038082F00LogP3 : Rat := ((16746416835863474739475501435106093266120647311192116110549410841 : Rat) / 129609457123123829615891582564883185102162042220638175345288882337467687961)
def q11EdgeS002G038082F00LogP4 : Rat := ((42844577324683583040026229415554449675636522762600960440597077919862869432061261301921 : Rat) / 655917052887199373735222576886394369509282037005742348237452076887523684834066427069536095995218081)
def q11EdgeS002G038082F00LogP5 : Rat := ((109614959673021951567930418503366697055919527300518910011442567076029081868907875818992515440814967107223401 : Rat) / 3319411945839186637869877176776188215396765601435436324873416699019163330977080069158127796495431386379322593593552363978601)
def q11EdgeS002G038082F00LogP6 : Rat := ((280442476840491633053245141231566965642056706801824595490623743229254143848149753661536809076307032313134430549431349292208327281 : Rat) / 16798611375750874415711930593493454946881982485720191187908465458365626520221223458702684083662012442676978604910774576226627838241539621742864337521)
theorem q11EdgeS002G038082F00LogH6_exact : hsum (q11EdgeS002G038082F00LogY ^ 2) 6 0 = q11EdgeS002G038082F00LogH6 := by
  have hBridge1 : q11EdgeS002G038082F00LogY = N3.frac (50580950109) (2249604205661) := rfl
  have hInt2 : (2249604205661 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2249604205661 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5060719082127658784446921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (50580950109 : Int) * (50580950109 : Int) * (5060719082127658784446921 : Int) = (2558432513929147111881 : Int) * 2249604205661 * 2249604205661 := rfl
  have hBridge6 : (q11EdgeS002G038082F00LogY * q11EdgeS002G038082F00LogY) = N3.frac (2558432513929147111881) (5060719082127658784446921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G038082F00LogY ^ 2) = (q11EdgeS002G038082F00LogY * q11EdgeS002G038082F00LogY) := pow_two q11EdgeS002G038082F00LogY
  have hBridge8 : (q11EdgeS002G038082F00LogY ^ 2) = N3.frac (2558432513929147111881) (5060719082127658784446921) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G038082F00LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G038082F00LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G038082F00LogH5_exact : hsum (q11EdgeS002G038082F00LogY ^ 2) 5 1 = q11EdgeS002G038082F00LogH5 := by
  have hBridge1 : q11EdgeS002G038082F00LogY = N3.frac (50580950109) (2249604205661) := rfl
  have hInt2 : (2249604205661 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2249604205661 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5060719082127658784446921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (50580950109 : Int) * (50580950109 : Int) * (5060719082127658784446921 : Int) = (2558432513929147111881 : Int) * 2249604205661 * 2249604205661 := rfl
  have hBridge6 : (q11EdgeS002G038082F00LogY * q11EdgeS002G038082F00LogY) = N3.frac (2558432513929147111881) (5060719082127658784446921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G038082F00LogY ^ 2) = (q11EdgeS002G038082F00LogY * q11EdgeS002G038082F00LogY) := pow_two q11EdgeS002G038082F00LogY
  have hBridge8 : (q11EdgeS002G038082F00LogY ^ 2) = N3.frac (2558432513929147111881) (5060719082127658784446921) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G038082F00LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G038082F00LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (5060719082127658784446921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2558432513929147111881 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 5060719082127658784446921 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G038082F00LogY ^ 2) * q11EdgeS002G038082F00LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G038082F00LogY ^ 2) * q11EdgeS002G038082F00LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G038082F00LogY ^ 2) * q11EdgeS002G038082F00LogH6)) = q11EdgeS002G038082F00LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G038082F00LogY ^ 2) 5 0 q11EdgeS002G038082F00LogH6 q11EdgeS002G038082F00LogH5 q11EdgeS002G038082F00LogH6_exact hBridge32
theorem q11EdgeS002G038082F00LogH4_exact : hsum (q11EdgeS002G038082F00LogY ^ 2) 4 2 = q11EdgeS002G038082F00LogH4 := by
  have hBridge1 : q11EdgeS002G038082F00LogY = N3.frac (50580950109) (2249604205661) := rfl
  have hInt2 : (2249604205661 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2249604205661 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5060719082127658784446921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (50580950109 : Int) * (50580950109 : Int) * (5060719082127658784446921 : Int) = (2558432513929147111881 : Int) * 2249604205661 * 2249604205661 := rfl
  have hBridge6 : (q11EdgeS002G038082F00LogY * q11EdgeS002G038082F00LogY) = N3.frac (2558432513929147111881) (5060719082127658784446921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G038082F00LogY ^ 2) = (q11EdgeS002G038082F00LogY * q11EdgeS002G038082F00LogY) := pow_two q11EdgeS002G038082F00LogY
  have hBridge8 : (q11EdgeS002G038082F00LogY ^ 2) = N3.frac (2558432513929147111881) (5060719082127658784446921) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G038082F00LogH4 = N3.frac (55690935796029608952923060) (501011189130638219660245179) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G038082F00LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (5060719082127658784446921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (55667909903404246628916131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2558432513929147111881 : Int) * (1 : Int) * (55667909903404246628916131 : Int) = (2558432513929147111881 : Int) * 5060719082127658784446921 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G038082F00LogY ^ 2) * q11EdgeS002G038082F00LogH5) = N3.frac (2558432513929147111881) (55667909903404246628916131) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (55667909903404246628916131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (501011189130638219660245179 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 55667909903404246628916131 + (2558432513929147111881 : Int) * 9) * (501011189130638219660245179 : Int) = (55690935796029608952923060 : Int) * 9 * 55667909903404246628916131 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G038082F00LogY ^ 2) * q11EdgeS002G038082F00LogH5)) = N3.frac (55690935796029608952923060) (501011189130638219660245179) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (501011189130638219660245179 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (501011189130638219660245179 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (55690935796029608952923060 : Int) * 501011189130638219660245179 = (55690935796029608952923060 : Int) * 501011189130638219660245179 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G038082F00LogY ^ 2) * q11EdgeS002G038082F00LogH5)) = q11EdgeS002G038082F00LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G038082F00LogY ^ 2) 4 1 q11EdgeS002G038082F00LogH5 q11EdgeS002G038082F00LogH4 q11EdgeS002G038082F00LogH5_exact hBridge32
theorem q11EdgeS002G038082F00LogH3_exact : hsum (q11EdgeS002G038082F00LogY ^ 2) 3 3 = q11EdgeS002G038082F00LogH3 := by
  have hBridge1 : q11EdgeS002G038082F00LogY = N3.frac (50580950109) (2249604205661) := rfl
  have hInt2 : (2249604205661 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2249604205661 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5060719082127658784446921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (50580950109 : Int) * (50580950109 : Int) * (5060719082127658784446921 : Int) = (2558432513929147111881 : Int) * 2249604205661 * 2249604205661 := rfl
  have hBridge6 : (q11EdgeS002G038082F00LogY * q11EdgeS002G038082F00LogY) = N3.frac (2558432513929147111881) (5060719082127658784446921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G038082F00LogY ^ 2) = (q11EdgeS002G038082F00LogY * q11EdgeS002G038082F00LogY) := pow_two q11EdgeS002G038082F00LogY
  have hBridge8 : (q11EdgeS002G038082F00LogY ^ 2) = N3.frac (2558432513929147111881) (5060719082127658784446921) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G038082F00LogH3 = N3.frac (281830472855443580865766078396078797210402378419431) (1972037577372248017700315370734342226803605711278557) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G038082F00LogH4 = N3.frac (55690935796029608952923060) (501011189130638219660245179) := rfl
  have hInt19 : (5060719082127658784446921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (501011189130638219660245179 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (281719653910321145385759338676334603829086530182651 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2558432513929147111881 : Int) * (55690935796029608952923060 : Int) * (281719653910321145385759338676334603829086530182651 : Int) = (15831277874633640000962817106313340187978319540 : Int) * 5060719082127658784446921 * 501011189130638219660245179 := rfl
  have hBridge23 : ((q11EdgeS002G038082F00LogY ^ 2) * q11EdgeS002G038082F00LogH4) = N3.frac (15831277874633640000962817106313340187978319540) (281719653910321145385759338676334603829086530182651) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (281719653910321145385759338676334603829086530182651 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1972037577372248017700315370734342226803605711278557 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 281719653910321145385759338676334603829086530182651 + (15831277874633640000962817106313340187978319540 : Int) * 7) * (1972037577372248017700315370734342226803605711278557 : Int) = (281830472855443580865766078396078797210402378419431 : Int) * 7 * 281719653910321145385759338676334603829086530182651 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G038082F00LogY ^ 2) * q11EdgeS002G038082F00LogH4)) = N3.frac (281830472855443580865766078396078797210402378419431) (1972037577372248017700315370734342226803605711278557) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1972037577372248017700315370734342226803605711278557 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1972037577372248017700315370734342226803605711278557 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (281830472855443580865766078396078797210402378419431 : Int) * 1972037577372248017700315370734342226803605711278557 = (281830472855443580865766078396078797210402378419431 : Int) * 1972037577372248017700315370734342226803605711278557 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G038082F00LogY ^ 2) * q11EdgeS002G038082F00LogH4)) = q11EdgeS002G038082F00LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G038082F00LogY ^ 2) 3 2 q11EdgeS002G038082F00LogH4 q11EdgeS002G038082F00LogH3 q11EdgeS002G038082F00LogH4_exact hBridge32
theorem q11EdgeS002G038082F00LogH2_exact : hsum (q11EdgeS002G038082F00LogY ^ 2) 2 4 = q11EdgeS002G038082F00LogH2 := by
  have hBridge1 : q11EdgeS002G038082F00LogY = N3.frac (50580950109) (2249604205661) := rfl
  have hInt2 : (2249604205661 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2249604205661 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5060719082127658784446921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (50580950109 : Int) * (50580950109 : Int) * (5060719082127658784446921 : Int) = (2558432513929147111881 : Int) * 2249604205661 * 2249604205661 := rfl
  have hBridge6 : (q11EdgeS002G038082F00LogY * q11EdgeS002G038082F00LogY) = N3.frac (2558432513929147111881) (5060719082127658784446921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G038082F00LogY ^ 2) = (q11EdgeS002G038082F00LogY * q11EdgeS002G038082F00LogY) := pow_two q11EdgeS002G038082F00LogY
  have hBridge8 : (q11EdgeS002G038082F00LogY ^ 2) = N3.frac (2558432513929147111881) (5060719082127658784446921) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G038082F00LogH2 = N3.frac (9983533419706381844304740920465963263425373666939060238941035992761518771552) (49899640992402674402118259287480026264332386254945697507936219699925059864985) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G038082F00LogH3 = N3.frac (281830472855443580865766078396078797210402378419431) (1972037577372248017700315370734342226803605711278557) := rfl
  have hInt19 : (5060719082127658784446921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1972037577372248017700315370734342226803605711278557 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (9979928198480534880423651857496005252866477250989139501587243939985011972997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2558432513929147111881 : Int) * (281830472855443580865766078396078797210402378419431 : Int) * (9979928198480534880423651857496005252866477250989139501587243939985011972997 : Int) = (721044245169392776217812593991602111779283189984147470758410555301359711 : Int) * 5060719082127658784446921 * 1972037577372248017700315370734342226803605711278557 := rfl
  have hBridge23 : ((q11EdgeS002G038082F00LogY ^ 2) * q11EdgeS002G038082F00LogH3) = N3.frac (721044245169392776217812593991602111779283189984147470758410555301359711) (9979928198480534880423651857496005252866477250989139501587243939985011972997) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (9979928198480534880423651857496005252866477250989139501587243939985011972997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (49899640992402674402118259287480026264332386254945697507936219699925059864985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 9979928198480534880423651857496005252866477250989139501587243939985011972997 + (721044245169392776217812593991602111779283189984147470758410555301359711 : Int) * 5) * (49899640992402674402118259287480026264332386254945697507936219699925059864985 : Int) = (9983533419706381844304740920465963263425373666939060238941035992761518771552 : Int) * 5 * 9979928198480534880423651857496005252866477250989139501587243939985011972997 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G038082F00LogY ^ 2) * q11EdgeS002G038082F00LogH3)) = N3.frac (9983533419706381844304740920465963263425373666939060238941035992761518771552) (49899640992402674402118259287480026264332386254945697507936219699925059864985) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (49899640992402674402118259287480026264332386254945697507936219699925059864985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (49899640992402674402118259287480026264332386254945697507936219699925059864985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (9983533419706381844304740920465963263425373666939060238941035992761518771552 : Int) * 49899640992402674402118259287480026264332386254945697507936219699925059864985 = (9983533419706381844304740920465963263425373666939060238941035992761518771552 : Int) * 49899640992402674402118259287480026264332386254945697507936219699925059864985 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G038082F00LogY ^ 2) * q11EdgeS002G038082F00LogH3)) = q11EdgeS002G038082F00LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G038082F00LogY ^ 2) 2 3 q11EdgeS002G038082F00LogH3 q11EdgeS002G038082F00LogH2 q11EdgeS002G038082F00LogH3_exact hBridge32
theorem q11EdgeS002G038082F00LogH1_exact : hsum (q11EdgeS002G038082F00LogY ^ 2) 1 5 = q11EdgeS002G038082F00LogH1 := by
  have hBridge1 : q11EdgeS002G038082F00LogY = N3.frac (50580950109) (2249604205661) := rfl
  have hInt2 : (2249604205661 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2249604205661 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5060719082127658784446921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (50580950109 : Int) * (50580950109 : Int) * (5060719082127658784446921 : Int) = (2558432513929147111881 : Int) * 2249604205661 * 2249604205661 := rfl
  have hBridge6 : (q11EdgeS002G038082F00LogY * q11EdgeS002G038082F00LogY) = N3.frac (2558432513929147111881) (5060719082127658784446921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G038082F00LogY ^ 2) = (q11EdgeS002G038082F00LogY * q11EdgeS002G038082F00LogY) := pow_two q11EdgeS002G038082F00LogY
  have hBridge8 : (q11EdgeS002G038082F00LogY ^ 2) = N3.frac (2558432513929147111881) (5060719082127658784446921) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G038082F00LogH1 = N3.frac (252604691951086384048462741444719697036346678148299739840759395461921892604044355094946473081630989121) (757584196084715276664182076303785496783220752741632412214257148805089855983346723265314190874476883555) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G038082F00LogH2 = N3.frac (9983533419706381844304740920465963263425373666939060238941035992761518771552) (49899640992402674402118259287480026264332386254945697507936219699925059864985) := rfl
  have hInt19 : (5060719082127658784446921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (49899640992402674402118259287480026264332386254945697507936219699925059864985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (252528065361571758888060692101261832261073584247210804071419049601696618661115574421771396958158961185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2558432513929147111881 : Int) * (9983533419706381844304740920465963263425373666939060238941035992761518771552 : Int) * (252528065361571758888060692101261832261073584247210804071419049601696618661115574421771396958158961185 : Int) = (25542196504875053467349781152621591757697967029645256446781953408424647642926891058358707824009312 : Int) * 5060719082127658784446921 * 49899640992402674402118259287480026264332386254945697507936219699925059864985 := rfl
  have hBridge23 : ((q11EdgeS002G038082F00LogY ^ 2) * q11EdgeS002G038082F00LogH2) = N3.frac (25542196504875053467349781152621591757697967029645256446781953408424647642926891058358707824009312) (252528065361571758888060692101261832261073584247210804071419049601696618661115574421771396958158961185) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (252528065361571758888060692101261832261073584247210804071419049601696618661115574421771396958158961185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (757584196084715276664182076303785496783220752741632412214257148805089855983346723265314190874476883555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 252528065361571758888060692101261832261073584247210804071419049601696618661115574421771396958158961185 + (25542196504875053467349781152621591757697967029645256446781953408424647642926891058358707824009312 : Int) * 3) * (757584196084715276664182076303785496783220752741632412214257148805089855983346723265314190874476883555 : Int) = (252604691951086384048462741444719697036346678148299739840759395461921892604044355094946473081630989121 : Int) * 3 * 252528065361571758888060692101261832261073584247210804071419049601696618661115574421771396958158961185 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G038082F00LogY ^ 2) * q11EdgeS002G038082F00LogH2)) = N3.frac (252604691951086384048462741444719697036346678148299739840759395461921892604044355094946473081630989121) (757584196084715276664182076303785496783220752741632412214257148805089855983346723265314190874476883555) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (757584196084715276664182076303785496783220752741632412214257148805089855983346723265314190874476883555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (757584196084715276664182076303785496783220752741632412214257148805089855983346723265314190874476883555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (252604691951086384048462741444719697036346678148299739840759395461921892604044355094946473081630989121 : Int) * 757584196084715276664182076303785496783220752741632412214257148805089855983346723265314190874476883555 = (252604691951086384048462741444719697036346678148299739840759395461921892604044355094946473081630989121 : Int) * 757584196084715276664182076303785496783220752741632412214257148805089855983346723265314190874476883555 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G038082F00LogY ^ 2) * q11EdgeS002G038082F00LogH2)) = q11EdgeS002G038082F00LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G038082F00LogY ^ 2) 1 4 q11EdgeS002G038082F00LogH2 q11EdgeS002G038082F00LogH1 q11EdgeS002G038082F00LogH2_exact hBridge32
theorem q11EdgeS002G038082F00LogH0_exact : hsum (q11EdgeS002G038082F00LogY ^ 2) 0 6 = q11EdgeS002G038082F00LogH0 := by
  have hBridge1 : q11EdgeS002G038082F00LogY = N3.frac (50580950109) (2249604205661) := rfl
  have hInt2 : (2249604205661 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2249604205661 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5060719082127658784446921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (50580950109 : Int) * (50580950109 : Int) * (5060719082127658784446921 : Int) = (2558432513929147111881 : Int) * 2249604205661 * 2249604205661 := rfl
  have hBridge6 : (q11EdgeS002G038082F00LogY * q11EdgeS002G038082F00LogY) = N3.frac (2558432513929147111881) (5060719082127658784446921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G038082F00LogY ^ 2) = (q11EdgeS002G038082F00LogY * q11EdgeS002G038082F00LogY) := pow_two q11EdgeS002G038082F00LogY
  have hBridge8 : (q11EdgeS002G038082F00LogY ^ 2) = N3.frac (2558432513929147111881) (5060719082127658784446921) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G038082F00LogH0 = N3.frac (1278189023167106427490101090807512548330961588563320675583319762867792466055057140485143095492595488672251731945040248958710252) (1277973599148086855579902713058832462927754756552642985076265429122377882426175826625879201650741083756039198533517660131761385) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G038082F00LogH1 = N3.frac (252604691951086384048462741444719697036346678148299739840759395461921892604044355094946473081630989121) (757584196084715276664182076303785496783220752741632412214257148805089855983346723265314190874476883555) := rfl
  have hInt19 : (5060719082127658784446921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (757584196084715276664182076303785496783220752741632412214257148805089855983346723265314190874476883555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1277973599148086855579902713058832462927754756552642985076265429122377882426175826625879201650741083756039198533517660131761385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2558432513929147111881 : Int) * (252604691951086384048462741444719697036346678148299739840759395461921892604044355094946473081630989121 : Int) * (1277973599148086855579902713058832462927754756552642985076265429122377882426175826625879201650741083756039198533517660131761385 : Int) = (215424019019571910198377748680085403206832010677690507054333745414583628881313859263893841854404916212533411522588826948867 : Int) * 5060719082127658784446921 * 757584196084715276664182076303785496783220752741632412214257148805089855983346723265314190874476883555 := rfl
  have hBridge23 : ((q11EdgeS002G038082F00LogY ^ 2) * q11EdgeS002G038082F00LogH1) = N3.frac (215424019019571910198377748680085403206832010677690507054333745414583628881313859263893841854404916212533411522588826948867) (1277973599148086855579902713058832462927754756552642985076265429122377882426175826625879201650741083756039198533517660131761385) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1277973599148086855579902713058832462927754756552642985076265429122377882426175826625879201650741083756039198533517660131761385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1277973599148086855579902713058832462927754756552642985076265429122377882426175826625879201650741083756039198533517660131761385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1277973599148086855579902713058832462927754756552642985076265429122377882426175826625879201650741083756039198533517660131761385 + (215424019019571910198377748680085403206832010677690507054333745414583628881313859263893841854404916212533411522588826948867 : Int) * 1) * (1277973599148086855579902713058832462927754756552642985076265429122377882426175826625879201650741083756039198533517660131761385 : Int) = (1278189023167106427490101090807512548330961588563320675583319762867792466055057140485143095492595488672251731945040248958710252 : Int) * 1 * 1277973599148086855579902713058832462927754756552642985076265429122377882426175826625879201650741083756039198533517660131761385 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G038082F00LogY ^ 2) * q11EdgeS002G038082F00LogH1)) = N3.frac (1278189023167106427490101090807512548330961588563320675583319762867792466055057140485143095492595488672251731945040248958710252) (1277973599148086855579902713058832462927754756552642985076265429122377882426175826625879201650741083756039198533517660131761385) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1277973599148086855579902713058832462927754756552642985076265429122377882426175826625879201650741083756039198533517660131761385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1277973599148086855579902713058832462927754756552642985076265429122377882426175826625879201650741083756039198533517660131761385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1278189023167106427490101090807512548330961588563320675583319762867792466055057140485143095492595488672251731945040248958710252 : Int) * 1277973599148086855579902713058832462927754756552642985076265429122377882426175826625879201650741083756039198533517660131761385 = (1278189023167106427490101090807512548330961588563320675583319762867792466055057140485143095492595488672251731945040248958710252 : Int) * 1277973599148086855579902713058832462927754756552642985076265429122377882426175826625879201650741083756039198533517660131761385 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G038082F00LogY ^ 2) * q11EdgeS002G038082F00LogH1)) = q11EdgeS002G038082F00LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G038082F00LogY ^ 2) 0 5 q11EdgeS002G038082F00LogH1 q11EdgeS002G038082F00LogH0 q11EdgeS002G038082F00LogH1_exact hBridge32
theorem q11EdgeS002G038082F00LogP0_exact : (q11EdgeS002G038082F00LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G038082F00LogP0 := by
  have hBridge1 : q11EdgeS002G038082F00LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G038082F00LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G038082F00LogP1_exact : (q11EdgeS002G038082F00LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G038082F00LogP1 := by
  have hBridge1 : q11EdgeS002G038082F00LogP1 = N3.frac (2558432513929147111881) (5060719082127658784446921) := rfl
  have hBridge2 : q11EdgeS002G038082F00LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G038082F00LogY = N3.frac (50580950109) (2249604205661) := rfl
  have hInt4 : (2249604205661 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2249604205661 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5060719082127658784446921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (50580950109 : Int) * (50580950109 : Int) * (5060719082127658784446921 : Int) = (2558432513929147111881 : Int) * 2249604205661 * 2249604205661 := rfl
  have hBridge8 : (q11EdgeS002G038082F00LogY * q11EdgeS002G038082F00LogY) = N3.frac (2558432513929147111881) (5060719082127658784446921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G038082F00LogY ^ 2) = (q11EdgeS002G038082F00LogY * q11EdgeS002G038082F00LogY) := pow_two q11EdgeS002G038082F00LogY
  have hBridge10 : (q11EdgeS002G038082F00LogY ^ 2) = N3.frac (2558432513929147111881) (5060719082127658784446921) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5060719082127658784446921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5060719082127658784446921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (2558432513929147111881 : Int) * (5060719082127658784446921 : Int) = (2558432513929147111881 : Int) * 1 * 5060719082127658784446921 := rfl
  have hBridge15 : (q11EdgeS002G038082F00LogP0 * (q11EdgeS002G038082F00LogY ^ 2)) = N3.frac (2558432513929147111881) (5060719082127658784446921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5060719082127658784446921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5060719082127658784446921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2558432513929147111881 : Int) * 5060719082127658784446921 = (2558432513929147111881 : Int) * 5060719082127658784446921 := rfl
  have hBridge19 : (q11EdgeS002G038082F00LogP0 * (q11EdgeS002G038082F00LogY ^ 2)) = q11EdgeS002G038082F00LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G038082F00LogY ^ 2) 0 q11EdgeS002G038082F00LogP0 q11EdgeS002G038082F00LogP1 q11EdgeS002G038082F00LogP0_exact hBridge19
theorem q11EdgeS002G038082F00LogP2_exact : (q11EdgeS002G038082F00LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G038082F00LogP2 := by
  have hBridge1 : q11EdgeS002G038082F00LogP2 = N3.frac (6545576928329815530656112329422803531358161) (25610877628211013216887212606939509439007866380241) := rfl
  have hBridge2 : q11EdgeS002G038082F00LogP1 = N3.frac (2558432513929147111881) (5060719082127658784446921) := rfl
  have hBridge3 : q11EdgeS002G038082F00LogY = N3.frac (50580950109) (2249604205661) := rfl
  have hInt4 : (2249604205661 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2249604205661 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5060719082127658784446921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (50580950109 : Int) * (50580950109 : Int) * (5060719082127658784446921 : Int) = (2558432513929147111881 : Int) * 2249604205661 * 2249604205661 := rfl
  have hBridge8 : (q11EdgeS002G038082F00LogY * q11EdgeS002G038082F00LogY) = N3.frac (2558432513929147111881) (5060719082127658784446921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G038082F00LogY ^ 2) = (q11EdgeS002G038082F00LogY * q11EdgeS002G038082F00LogY) := pow_two q11EdgeS002G038082F00LogY
  have hBridge10 : (q11EdgeS002G038082F00LogY ^ 2) = N3.frac (2558432513929147111881) (5060719082127658784446921) := hBridge9.trans hBridge8
  have hInt11 : (5060719082127658784446921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5060719082127658784446921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (25610877628211013216887212606939509439007866380241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2558432513929147111881 : Int) * (2558432513929147111881 : Int) * (25610877628211013216887212606939509439007866380241 : Int) = (6545576928329815530656112329422803531358161 : Int) * 5060719082127658784446921 * 5060719082127658784446921 := rfl
  have hBridge15 : (q11EdgeS002G038082F00LogP1 * (q11EdgeS002G038082F00LogY ^ 2)) = N3.frac (6545576928329815530656112329422803531358161) (25610877628211013216887212606939509439007866380241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (25610877628211013216887212606939509439007866380241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (25610877628211013216887212606939509439007866380241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (6545576928329815530656112329422803531358161 : Int) * 25610877628211013216887212606939509439007866380241 = (6545576928329815530656112329422803531358161 : Int) * 25610877628211013216887212606939509439007866380241 := rfl
  have hBridge19 : (q11EdgeS002G038082F00LogP1 * (q11EdgeS002G038082F00LogY ^ 2)) = q11EdgeS002G038082F00LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G038082F00LogY ^ 2) 1 q11EdgeS002G038082F00LogP1 q11EdgeS002G038082F00LogP2 q11EdgeS002G038082F00LogP1_exact hBridge19
theorem q11EdgeS002G038082F00LogP3_exact : (q11EdgeS002G038082F00LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G038082F00LogP3 := by
  have hBridge1 : q11EdgeS002G038082F00LogP3 = N3.frac (16746416835863474739475501435106093266120647311192116110549410841) (129609457123123829615891582564883185102162042220638175345288882337467687961) := rfl
  have hBridge2 : q11EdgeS002G038082F00LogP2 = N3.frac (6545576928329815530656112329422803531358161) (25610877628211013216887212606939509439007866380241) := rfl
  have hBridge3 : q11EdgeS002G038082F00LogY = N3.frac (50580950109) (2249604205661) := rfl
  have hInt4 : (2249604205661 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2249604205661 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5060719082127658784446921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (50580950109 : Int) * (50580950109 : Int) * (5060719082127658784446921 : Int) = (2558432513929147111881 : Int) * 2249604205661 * 2249604205661 := rfl
  have hBridge8 : (q11EdgeS002G038082F00LogY * q11EdgeS002G038082F00LogY) = N3.frac (2558432513929147111881) (5060719082127658784446921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G038082F00LogY ^ 2) = (q11EdgeS002G038082F00LogY * q11EdgeS002G038082F00LogY) := pow_two q11EdgeS002G038082F00LogY
  have hBridge10 : (q11EdgeS002G038082F00LogY ^ 2) = N3.frac (2558432513929147111881) (5060719082127658784446921) := hBridge9.trans hBridge8
  have hInt11 : (25610877628211013216887212606939509439007866380241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5060719082127658784446921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (129609457123123829615891582564883185102162042220638175345288882337467687961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (6545576928329815530656112329422803531358161 : Int) * (2558432513929147111881 : Int) * (129609457123123829615891582564883185102162042220638175345288882337467687961 : Int) = (16746416835863474739475501435106093266120647311192116110549410841 : Int) * 25610877628211013216887212606939509439007866380241 * 5060719082127658784446921 := rfl
  have hBridge15 : (q11EdgeS002G038082F00LogP2 * (q11EdgeS002G038082F00LogY ^ 2)) = N3.frac (16746416835863474739475501435106093266120647311192116110549410841) (129609457123123829615891582564883185102162042220638175345288882337467687961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (129609457123123829615891582564883185102162042220638175345288882337467687961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (129609457123123829615891582564883185102162042220638175345288882337467687961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (16746416835863474739475501435106093266120647311192116110549410841 : Int) * 129609457123123829615891582564883185102162042220638175345288882337467687961 = (16746416835863474739475501435106093266120647311192116110549410841 : Int) * 129609457123123829615891582564883185102162042220638175345288882337467687961 := rfl
  have hBridge19 : (q11EdgeS002G038082F00LogP2 * (q11EdgeS002G038082F00LogY ^ 2)) = q11EdgeS002G038082F00LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G038082F00LogY ^ 2) 2 q11EdgeS002G038082F00LogP2 q11EdgeS002G038082F00LogP3 q11EdgeS002G038082F00LogP2_exact hBridge19
theorem q11EdgeS002G038082F00LogP4_exact : (q11EdgeS002G038082F00LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G038082F00LogP4 := by
  have hBridge1 : q11EdgeS002G038082F00LogP4 = N3.frac (42844577324683583040026229415554449675636522762600960440597077919862869432061261301921) (655917052887199373735222576886394369509282037005742348237452076887523684834066427069536095995218081) := rfl
  have hBridge2 : q11EdgeS002G038082F00LogP3 = N3.frac (16746416835863474739475501435106093266120647311192116110549410841) (129609457123123829615891582564883185102162042220638175345288882337467687961) := rfl
  have hBridge3 : q11EdgeS002G038082F00LogY = N3.frac (50580950109) (2249604205661) := rfl
  have hInt4 : (2249604205661 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2249604205661 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5060719082127658784446921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (50580950109 : Int) * (50580950109 : Int) * (5060719082127658784446921 : Int) = (2558432513929147111881 : Int) * 2249604205661 * 2249604205661 := rfl
  have hBridge8 : (q11EdgeS002G038082F00LogY * q11EdgeS002G038082F00LogY) = N3.frac (2558432513929147111881) (5060719082127658784446921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G038082F00LogY ^ 2) = (q11EdgeS002G038082F00LogY * q11EdgeS002G038082F00LogY) := pow_two q11EdgeS002G038082F00LogY
  have hBridge10 : (q11EdgeS002G038082F00LogY ^ 2) = N3.frac (2558432513929147111881) (5060719082127658784446921) := hBridge9.trans hBridge8
  have hInt11 : (129609457123123829615891582564883185102162042220638175345288882337467687961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5060719082127658784446921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (655917052887199373735222576886394369509282037005742348237452076887523684834066427069536095995218081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (16746416835863474739475501435106093266120647311192116110549410841 : Int) * (2558432513929147111881 : Int) * (655917052887199373735222576886394369509282037005742348237452076887523684834066427069536095995218081 : Int) = (42844577324683583040026229415554449675636522762600960440597077919862869432061261301921 : Int) * 129609457123123829615891582564883185102162042220638175345288882337467687961 * 5060719082127658784446921 := rfl
  have hBridge15 : (q11EdgeS002G038082F00LogP3 * (q11EdgeS002G038082F00LogY ^ 2)) = N3.frac (42844577324683583040026229415554449675636522762600960440597077919862869432061261301921) (655917052887199373735222576886394369509282037005742348237452076887523684834066427069536095995218081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (655917052887199373735222576886394369509282037005742348237452076887523684834066427069536095995218081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (655917052887199373735222576886394369509282037005742348237452076887523684834066427069536095995218081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (42844577324683583040026229415554449675636522762600960440597077919862869432061261301921 : Int) * 655917052887199373735222576886394369509282037005742348237452076887523684834066427069536095995218081 = (42844577324683583040026229415554449675636522762600960440597077919862869432061261301921 : Int) * 655917052887199373735222576886394369509282037005742348237452076887523684834066427069536095995218081 := rfl
  have hBridge19 : (q11EdgeS002G038082F00LogP3 * (q11EdgeS002G038082F00LogY ^ 2)) = q11EdgeS002G038082F00LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G038082F00LogY ^ 2) 3 q11EdgeS002G038082F00LogP3 q11EdgeS002G038082F00LogP4 q11EdgeS002G038082F00LogP3_exact hBridge19
theorem q11EdgeS002G038082F00LogP5_exact : (q11EdgeS002G038082F00LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G038082F00LogP5 := by
  have hBridge1 : q11EdgeS002G038082F00LogP5 = N3.frac (109614959673021951567930418503366697055919527300518910011442567076029081868907875818992515440814967107223401) (3319411945839186637869877176776188215396765601435436324873416699019163330977080069158127796495431386379322593593552363978601) := rfl
  have hBridge2 : q11EdgeS002G038082F00LogP4 = N3.frac (42844577324683583040026229415554449675636522762600960440597077919862869432061261301921) (655917052887199373735222576886394369509282037005742348237452076887523684834066427069536095995218081) := rfl
  have hBridge3 : q11EdgeS002G038082F00LogY = N3.frac (50580950109) (2249604205661) := rfl
  have hInt4 : (2249604205661 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2249604205661 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5060719082127658784446921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (50580950109 : Int) * (50580950109 : Int) * (5060719082127658784446921 : Int) = (2558432513929147111881 : Int) * 2249604205661 * 2249604205661 := rfl
  have hBridge8 : (q11EdgeS002G038082F00LogY * q11EdgeS002G038082F00LogY) = N3.frac (2558432513929147111881) (5060719082127658784446921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G038082F00LogY ^ 2) = (q11EdgeS002G038082F00LogY * q11EdgeS002G038082F00LogY) := pow_two q11EdgeS002G038082F00LogY
  have hBridge10 : (q11EdgeS002G038082F00LogY ^ 2) = N3.frac (2558432513929147111881) (5060719082127658784446921) := hBridge9.trans hBridge8
  have hInt11 : (655917052887199373735222576886394369509282037005742348237452076887523684834066427069536095995218081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5060719082127658784446921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3319411945839186637869877176776188215396765601435436324873416699019163330977080069158127796495431386379322593593552363978601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (42844577324683583040026229415554449675636522762600960440597077919862869432061261301921 : Int) * (2558432513929147111881 : Int) * (3319411945839186637869877176776188215396765601435436324873416699019163330977080069158127796495431386379322593593552363978601 : Int) = (109614959673021951567930418503366697055919527300518910011442567076029081868907875818992515440814967107223401 : Int) * 655917052887199373735222576886394369509282037005742348237452076887523684834066427069536095995218081 * 5060719082127658784446921 := rfl
  have hBridge15 : (q11EdgeS002G038082F00LogP4 * (q11EdgeS002G038082F00LogY ^ 2)) = N3.frac (109614959673021951567930418503366697055919527300518910011442567076029081868907875818992515440814967107223401) (3319411945839186637869877176776188215396765601435436324873416699019163330977080069158127796495431386379322593593552363978601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3319411945839186637869877176776188215396765601435436324873416699019163330977080069158127796495431386379322593593552363978601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3319411945839186637869877176776188215396765601435436324873416699019163330977080069158127796495431386379322593593552363978601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (109614959673021951567930418503366697055919527300518910011442567076029081868907875818992515440814967107223401 : Int) * 3319411945839186637869877176776188215396765601435436324873416699019163330977080069158127796495431386379322593593552363978601 = (109614959673021951567930418503366697055919527300518910011442567076029081868907875818992515440814967107223401 : Int) * 3319411945839186637869877176776188215396765601435436324873416699019163330977080069158127796495431386379322593593552363978601 := rfl
  have hBridge19 : (q11EdgeS002G038082F00LogP4 * (q11EdgeS002G038082F00LogY ^ 2)) = q11EdgeS002G038082F00LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G038082F00LogY ^ 2) 4 q11EdgeS002G038082F00LogP4 q11EdgeS002G038082F00LogP5 q11EdgeS002G038082F00LogP4_exact hBridge19
theorem q11EdgeS002G038082F00LogP6_exact : (q11EdgeS002G038082F00LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G038082F00LogP6 := by
  have hBridge1 : q11EdgeS002G038082F00LogP6 = N3.frac (280442476840491633053245141231566965642056706801824595490623743229254143848149753661536809076307032313134430549431349292208327281) (16798611375750874415711930593493454946881982485720191187908465458365626520221223458702684083662012442676978604910774576226627838241539621742864337521) := rfl
  have hBridge2 : q11EdgeS002G038082F00LogP5 = N3.frac (109614959673021951567930418503366697055919527300518910011442567076029081868907875818992515440814967107223401) (3319411945839186637869877176776188215396765601435436324873416699019163330977080069158127796495431386379322593593552363978601) := rfl
  have hBridge3 : q11EdgeS002G038082F00LogY = N3.frac (50580950109) (2249604205661) := rfl
  have hInt4 : (2249604205661 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2249604205661 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5060719082127658784446921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (50580950109 : Int) * (50580950109 : Int) * (5060719082127658784446921 : Int) = (2558432513929147111881 : Int) * 2249604205661 * 2249604205661 := rfl
  have hBridge8 : (q11EdgeS002G038082F00LogY * q11EdgeS002G038082F00LogY) = N3.frac (2558432513929147111881) (5060719082127658784446921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G038082F00LogY ^ 2) = (q11EdgeS002G038082F00LogY * q11EdgeS002G038082F00LogY) := pow_two q11EdgeS002G038082F00LogY
  have hBridge10 : (q11EdgeS002G038082F00LogY ^ 2) = N3.frac (2558432513929147111881) (5060719082127658784446921) := hBridge9.trans hBridge8
  have hInt11 : (3319411945839186637869877176776188215396765601435436324873416699019163330977080069158127796495431386379322593593552363978601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5060719082127658784446921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (16798611375750874415711930593493454946881982485720191187908465458365626520221223458702684083662012442676978604910774576226627838241539621742864337521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (109614959673021951567930418503366697055919527300518910011442567076029081868907875818992515440814967107223401 : Int) * (2558432513929147111881 : Int) * (16798611375750874415711930593493454946881982485720191187908465458365626520221223458702684083662012442676978604910774576226627838241539621742864337521 : Int) = (280442476840491633053245141231566965642056706801824595490623743229254143848149753661536809076307032313134430549431349292208327281 : Int) * 3319411945839186637869877176776188215396765601435436324873416699019163330977080069158127796495431386379322593593552363978601 * 5060719082127658784446921 := rfl
  have hBridge15 : (q11EdgeS002G038082F00LogP5 * (q11EdgeS002G038082F00LogY ^ 2)) = N3.frac (280442476840491633053245141231566965642056706801824595490623743229254143848149753661536809076307032313134430549431349292208327281) (16798611375750874415711930593493454946881982485720191187908465458365626520221223458702684083662012442676978604910774576226627838241539621742864337521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (16798611375750874415711930593493454946881982485720191187908465458365626520221223458702684083662012442676978604910774576226627838241539621742864337521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (16798611375750874415711930593493454946881982485720191187908465458365626520221223458702684083662012442676978604910774576226627838241539621742864337521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (280442476840491633053245141231566965642056706801824595490623743229254143848149753661536809076307032313134430549431349292208327281 : Int) * 16798611375750874415711930593493454946881982485720191187908465458365626520221223458702684083662012442676978604910774576226627838241539621742864337521 = (280442476840491633053245141231566965642056706801824595490623743229254143848149753661536809076307032313134430549431349292208327281 : Int) * 16798611375750874415711930593493454946881982485720191187908465458365626520221223458702684083662012442676978604910774576226627838241539621742864337521 := rfl
  have hBridge19 : (q11EdgeS002G038082F00LogP5 * (q11EdgeS002G038082F00LogY ^ 2)) = q11EdgeS002G038082F00LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G038082F00LogY ^ 2) 5 q11EdgeS002G038082F00LogP5 q11EdgeS002G038082F00LogP6 q11EdgeS002G038082F00LogP5_exact hBridge19
def q11EdgeS002G038082F00LogPositive : QI := ⟨((72994442433 : Rat) / 34359738368), ((1167911078929 : Rat) / 549755813888)⟩
theorem q11EdgeS002G038082F00LogPositive_exact : logPos q11EdgeS002G038082F00LogArgument q11EdgeS002G038082F00LogK = q11EdgeS002G038082F00LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G038082F00LogArgument q11EdgeS002G038082F00LogK q11EdgeS002G038082F00LogDown q11EdgeS002G038082F00LogUp q11EdgeS002G038082F00LogY q11EdgeS002G038082F00LogH0 q11EdgeS002G038082F00LogP6 q11EdgeS002G038082F00LogPositive
    q11EdgeS002G038082F00LogDown_exact q11EdgeS002G038082F00LogUp_exact q11EdgeS002G038082F00LogY_exact q11EdgeS002G038082F00LogH0_exact q11EdgeS002G038082F00LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G038082F00LogDown = N3.frac (1150092577885) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G038082F00LogUp = N3.frac (575046288943) (549755813888) := rfl
  have hBridge6 : q11EdgeS002G038082F00LogY = N3.frac (50580950109) (2249604205661) := rfl
  have hBridge7 : q11EdgeS002G038082F00LogH0 = N3.frac (1278189023167106427490101090807512548330961588563320675583319762867792466055057140485143095492595488672251731945040248958710252) (1277973599148086855579902713058832462927754756552642985076265429122377882426175826625879201650741083756039198533517660131761385) := rfl
  have hBridge8 : q11EdgeS002G038082F00LogP6 = N3.frac (280442476840491633053245141231566965642056706801824595490623743229254143848149753661536809076307032313134430549431349292208327281) (16798611375750874415711930593493454946881982485720191187908465458365626520221223458702684083662012442676978604910774576226627838241539621742864337521) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1150092577885 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1150092577884 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G038082F00LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (2249604205661 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2249604205660 rfl
  have hInt15 : (0 : Int) * 2249604205661 ≤ (50580950109 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 50580950109 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS002G038082F00LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2249604205661 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1277973599148086855579902713058832462927754756552642985076265429122377882426175826625879201650741083756039198533517660131761385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2874934783367261157054662268326373614324671969544822857172615968185242192554812521930631035255256235674982831528573071904826439099718200485 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (50580950109 : Int) * (1278189023167106427490101090807512548330961588563320675583319762867792466055057140485143095492595488672251731945040248958710252 : Int) * (2874934783367261157054662268326373614324671969544822857172615968185242192554812521930631035255256235674982831528573071904826439099718200485 : Int) = (64652015210686855378770029365501270729519819331116708079048071398209521488496921270023226968836795191449639506200922362577462457398817468 : Int) * 2249604205661 * 1277973599148086855579902713058832462927754756552642985076265429122377882426175826625879201650741083756039198533517660131761385 := rfl
  have hBridge21 : (q11EdgeS002G038082F00LogY * q11EdgeS002G038082F00LogH0) = N3.frac (64652015210686855378770029365501270729519819331116708079048071398209521488496921270023226968836795191449639506200922362577462457398817468) (2874934783367261157054662268326373614324671969544822857172615968185242192554812521930631035255256235674982831528573071904826439099718200485) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (2874934783367261157054662268326373614324671969544822857172615968185242192554812521930631035255256235674982831528573071904826439099718200485 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2874934783367261157054662268326373614324671969544822857172615968185242192554812521930631035255256235674982831528573071904826439099718200485 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (64652015210686855378770029365501270729519819331116708079048071398209521488496921270023226968836795191449639506200922362577462457398817468 : Int) * (2874934783367261157054662268326373614324671969544822857172615968185242192554812521930631035255256235674982831528573071904826439099718200485 : Int) = (129304030421373710757540058731002541459039638662233416158096142796419042976993842540046453937673590382899279012401844725154924914797634936 : Int) * 1 * 2874934783367261157054662268326373614324671969544822857172615968185242192554812521930631035255256235674982831528573071904826439099718200485 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS002G038082F00LogY * q11EdgeS002G038082F00LogH0)) = N3.frac (129304030421373710757540058731002541459039638662233416158096142796419042976993842540046453937673590382899279012401844725154924914797634936) (2874934783367261157054662268326373614324671969544822857172615968185242192554812521930631035255256235674982831528573071904826439099718200485) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2249604205661 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (16798611375750874415711930593493454946881982485720191187908465458365626520221223458702684083662012442676978604910774576226627838241539621742864337521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (37790226800153884237383805120576608010782933158501484972783875425444061515328860952808430665595109169109042750911794994332537012764028339824514732403814202906381 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (50580950109 : Int) * (280442476840491633053245141231566965642056706801824595490623743229254143848149753661536809076307032313134430549431349292208327281 : Int) * (37790226800153884237383805120576608010782933158501484972783875425444061515328860952808430665595109169109042750911794994332537012764028339824514732403814202906381 : Int) = (14185046929513295242498127829180547505033387438891930814680345933569730399264771961914833412155744375396503497030912536869741864634604623629 : Int) * 2249604205661 * 16798611375750874415711930593493454946881982485720191187908465458365626520221223458702684083662012442676978604910774576226627838241539621742864337521 := rfl
  have hBridge31 : (q11EdgeS002G038082F00LogY * q11EdgeS002G038082F00LogP6) = N3.frac (14185046929513295242498127829180547505033387438891930814680345933569730399264771961914833412155744375396503497030912536869741864634604623629) (37790226800153884237383805120576608010782933158501484972783875425444061515328860952808430665595109169109042750911794994332537012764028339824514732403814202906381) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2249604205661 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2249604205661 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (5060719082127658784446921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (50580950109 : Int) * (50580950109 : Int) * (5060719082127658784446921 : Int) = (2558432513929147111881 : Int) * 2249604205661 * 2249604205661 := rfl
  have hBridge36 : (q11EdgeS002G038082F00LogY * q11EdgeS002G038082F00LogY) = N3.frac (2558432513929147111881) (5060719082127658784446921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS002G038082F00LogY ^ 2) = (q11EdgeS002G038082F00LogY * q11EdgeS002G038082F00LogY) := pow_two q11EdgeS002G038082F00LogY
  have hBridge38 : (q11EdgeS002G038082F00LogY ^ 2) = N3.frac (2558432513929147111881) (5060719082127658784446921) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (5060719082127658784446921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (5060719082127658784446921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 5060719082127658784446921 - (2558432513929147111881 : Int) * 1) * (5060719082127658784446921 : Int) = (5058160649613729637335040 : Int) * 1 * 5060719082127658784446921 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS002G038082F00LogY ^ 2)) = N3.frac (5058160649613729637335040) (5060719082127658784446921) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (37790226800153884237383805120576608010782933158501484972783875425444061515328860952808430665595109169109042750911794994332537012764028339824514732403814202906381 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5060719082127658784446921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (37771122055672864367475278974172122457158686723145133926188131882342280247992412902796104275707464606490517782086076737158052264551809713532429669888108726845440 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (5058160649613729637335040 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (14185046929513295242498127829180547505033387438891930814680345933569730399264771961914833412155744375396503497030912536869741864634604623629 : Int) * 5060719082127658784446921 * (37771122055672864367475278974172122457158686723145133926188131882342280247992412902796104275707464606490517782086076737158052264551809713532429669888108726845440 : Int) = (14185046929513295242498127829180547505033387438891930814680345933569730399264771961914833412155744375396503497030912536869741864634604623629 : Int) * 37790226800153884237383805120576608010782933158501484972783875425444061515328860952808430665595109169109042750911794994332537012764028339824514732403814202906381 * (5058160649613729637335040 : Int) := rfl
  have hBridge49 : ((q11EdgeS002G038082F00LogY * q11EdgeS002G038082F00LogP6) / ((1 : Rat) - (q11EdgeS002G038082F00LogY ^ 2))) = N3.frac (14185046929513295242498127829180547505033387438891930814680345933569730399264771961914833412155744375396503497030912536869741864634604623629) (37771122055672864367475278974172122457158686723145133926188131882342280247992412902796104275707464606490517782086076737158052264551809713532429669888108726845440) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (37771122055672864367475278974172122457158686723145133926188131882342280247992412902796104275707464606490517782086076737158052264551809713532429669888108726845440 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (18885561027836432183737639487086061228579343361572566963094065941171140123996206451398052137853732303245258891043038368579026132275904856766214834944054363422720 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (14185046929513295242498127829180547505033387438891930814680345933569730399264771961914833412155744375396503497030912536869741864634604623629 : Int) * (18885561027836432183737639487086061228579343361572566963094065941171140123996206451398052137853732303245258891043038368579026132275904856766214834944054363422720 : Int) = (14185046929513295242498127829180547505033387438891930814680345933569730399264771961914833412155744375396503497030912536869741864634604623629 : Int) * 1 * 37771122055672864367475278974172122457158686723145133926188131882342280247992412902796104275707464606490517782086076737158052264551809713532429669888108726845440 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS002G038082F00LogY * q11EdgeS002G038082F00LogP6) / ((1 : Rat) - (q11EdgeS002G038082F00LogY ^ 2)))) = N3.frac (14185046929513295242498127829180547505033387438891930814680345933569730399264771961914833412155744375396503497030912536869741864634604623629) (18885561027836432183737639487086061228579343361572566963094065941171140123996206451398052137853732303245258891043038368579026132275904856766214834944054363422720) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge60 : (q11EdgeS002G038082F00LogK : Rat) = (3 : Rat) := by simp only [q11EdgeS002G038082F00LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS002G038082F00LogK : Rat) = N3.frac (3) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (3 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS002G038082F00LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((575046288943 : Int) * 1099511627776 - (1150092577885 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge70 : (q11EdgeS002G038082F00LogUp - q11EdgeS002G038082F00LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1150092577885 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1150092577885 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 1099511627776 * (1150092577885 : Int) = (1 : Int) * 1099511627776 * (1150092577885 : Int) := rfl
  have hBridge76 : ((q11EdgeS002G038082F00LogUp - q11EdgeS002G038082F00LogDown) / q11EdgeS002G038082F00LogDown) = N3.frac (1) (1150092577885) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (2874934783367261157054662268326373614324671969544822857172615968185242192554812521930631035255256235674982831528573071904826439099718200485 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (18885561027836432183737639487086061228579343361572566963094065941171140123996206451398052137853732303245258891043038368579026132275904856766214834944054363422720 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (1454188199143405278147798240505626714600609438841087656158243077470177789547707896757650014614737387349884934610313954380585012185244673970998542290692185983549440 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((129304030421373710757540058731002541459039638662233416158096142796419042976993842540046453937673590382899279012401844725154924914797634936 : Int) * 18885561027836432183737639487086061228579343361572566963094065941171140123996206451398052137853732303245258891043038368579026132275904856766214834944054363422720 - (14185046929513295242498127829180547505033387438891930814680345933569730399264771961914833412155744375396503497030912536869741864634604623629 : Int) * 2874934783367261157054662268326373614324671969544822857172615968185242192554812521930631035255256235674982831528573071904826439099718200485) * (1454188199143405278147798240505626714600609438841087656158243077470177789547707896757650014614737387349884934610313954380585012185244673970998542290692185983549440 : Int) = (65404055851384910796244328587552579750052487887698798578006728456895779865232115611118655402444766421357435108110429603246123104148008307159004668941495228076311 : Int) * 2874934783367261157054662268326373614324671969544822857172615968185242192554812521930631035255256235674982831528573071904826439099718200485 * 18885561027836432183737639487086061228579343361572566963094065941171140123996206451398052137853732303245258891043038368579026132275904856766214834944054363422720 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS002G038082F00LogY * q11EdgeS002G038082F00LogH0)) - ((2 : Rat) * ((q11EdgeS002G038082F00LogY * q11EdgeS002G038082F00LogP6) / ((1 : Rat) - (q11EdgeS002G038082F00LogY ^ 2))))) = N3.frac (65404055851384910796244328587552579750052487887698798578006728456895779865232115611118655402444766421357435108110429603246123104148008307159004668941495228076311) (1454188199143405278147798240505626714600609438841087656158243077470177789547707896757650014614737387349884934610313954380585012185244673970998542290692185983549440) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (3 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (2079441541679835928251 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS002G038082F00LogK : Rat) * L2.lo) = N3.frac (2079441541679835928251) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (1454188199143405278147798240505626714600609438841087656158243077470177789547707896757650014614737387349884934610313954380585012185244673970998542290692185983549440 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (138682193674412277045039962816775008640347427257641568771194751498239306406756200481190682851289499983776563130408664167459965914272754094219068745679110144000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((65404055851384910796244328587552579750052487887698798578006728456895779865232115611118655402444766421357435108110429603246123104148008307159004668941495228076311 : Int) * 1000000000000000000000 + (2079441541679835928251 : Int) * 1454188199143405278147798240505626714600609438841087656158243077470177789547707896757650014614737387349884934610313954380585012185244673970998542290692185983549440) * (138682193674412277045039962816775008640347427257641568771194751498239306406756200481190682851289499983776563130408664167459965914272754094219068745679110144000000000000000000000 : Int) = (294618931443288025530981302062641418183891130832630552387297143337904144594528650263775313260386149535513856657072971614175486131572766313822628178909280458252674226639338012519 : Int) * 1454188199143405278147798240505626714600609438841087656158243077470177789547707896757650014614737387349884934610313954380585012185244673970998542290692185983549440 * 1000000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS002G038082F00LogY * q11EdgeS002G038082F00LogH0)) - ((2 : Rat) * ((q11EdgeS002G038082F00LogY * q11EdgeS002G038082F00LogP6) / ((1 : Rat) - (q11EdgeS002G038082F00LogY ^ 2))))) + ((q11EdgeS002G038082F00LogK : Rat) * L2.lo)) = N3.frac (294618931443288025530981302062641418183891130832630552387297143337904144594528650263775313260386149535513856657072971614175486131572766313822628178909280458252674226639338012519) (138682193674412277045039962816775008640347427257641568771194751498239306406756200481190682851289499983776563130408664167459965914272754094219068745679110144000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (2874934783367261157054662268326373614324671969544822857172615968185242192554812521930631035255256235674982831528573071904826439099718200485 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (18885561027836432183737639487086061228579343361572566963094065941171140123996206451398052137853732303245258891043038368579026132275904856766214834944054363422720 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1454188199143405278147798240505626714600609438841087656158243077470177789547707896757650014614737387349884934610313954380585012185244673970998542290692185983549440 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((129304030421373710757540058731002541459039638662233416158096142796419042976993842540046453937673590382899279012401844725154924914797634936 : Int) * 18885561027836432183737639487086061228579343361572566963094065941171140123996206451398052137853732303245258891043038368579026132275904856766214834944054363422720 + (14185046929513295242498127829180547505033387438891930814680345933569730399264771961914833412155744375396503497030912536869741864634604623629 : Int) * 2874934783367261157054662268326373614324671969544822857172615968185242192554812521930631035255256235674982831528573071904826439099718200485) * (1454188199143405278147798240505626714600609438841087656158243077470177789547707896757650014614737387349884934610313954380585012185244673970998542290692185983549440 : Int) = (65404055851384910798428825814697627217397199573392602893781870122485137210692888884888393883931541303492319453582414237057184642690768837836944916095224340115177 : Int) * 2874934783367261157054662268326373614324671969544822857172615968185242192554812521930631035255256235674982831528573071904826439099718200485 * 18885561027836432183737639487086061228579343361572566963094065941171140123996206451398052137853732303245258891043038368579026132275904856766214834944054363422720 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS002G038082F00LogY * q11EdgeS002G038082F00LogH0)) + ((2 : Rat) * ((q11EdgeS002G038082F00LogY * q11EdgeS002G038082F00LogP6) / ((1 : Rat) - (q11EdgeS002G038082F00LogY ^ 2))))) = N3.frac (65404055851384910798428825814697627217397199573392602893781870122485137210692888884888393883931541303492319453582414237057184642690768837836944916095224340115177) (1454188199143405278147798240505626714600609438841087656158243077470177789547707896757650014614737387349884934610313954380585012185244673970998542290692185983549440) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (1454188199143405278147798240505626714600609438841087656158243077470177789547707896757650014614737387349884934610313954380585012185244673970998542290692185983549440 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1150092577885 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1454188199143405278147798240505626714600609438841087656158243077470177789547707896757650014614737387349884934610313954380585012185244673970998542290692185983549440 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((65404055851384910798428825814697627217397199573392602893781870122485137210692888884888393883931541303492319453582414237057184642690768837836944916095224340115177 : Int) * 1150092577885 + (1 : Int) * 1454188199143405278147798240505626714600609438841087656158243077470177789547707896757650014614737387349884934610313954380585012185244673970998542290692185983549440) * (1454188199143405278147798240505626714600609438841087656158243077470177789547707896757650014614737387349884934610313954380585012185244673970998542290692185983549440 : Int) = (65404055852649320487792817512785654775980183389359505497058457353478510866769483233623088741567723634583667784521204099127118623708623402239062072334486685183721 : Int) * 1454188199143405278147798240505626714600609438841087656158243077470177789547707896757650014614737387349884934610313954380585012185244673970998542290692185983549440 * 1150092577885 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS002G038082F00LogY * q11EdgeS002G038082F00LogH0)) + ((2 : Rat) * ((q11EdgeS002G038082F00LogY * q11EdgeS002G038082F00LogP6) / ((1 : Rat) - (q11EdgeS002G038082F00LogY ^ 2))))) + ((q11EdgeS002G038082F00LogUp - q11EdgeS002G038082F00LogDown) / q11EdgeS002G038082F00LogDown)) = N3.frac (65404055852649320487792817512785654775980183389359505497058457353478510866769483233623088741567723634583667784521204099127118623708623402239062072334486685183721) (1454188199143405278147798240505626714600609438841087656158243077470177789547707896757650014614737387349884934610313954380585012185244673970998542290692185983549440) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (3 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (1039720770839917964127 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS002G038082F00LogK : Rat) * L2.hi) = N3.frac (1039720770839917964127) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (1454188199143405278147798240505626714600609438841087656158243077470177789547707896757650014614737387349884934610313954380585012185244673970998542290692185983549440 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (138682193674412277045039962816775008640347427257641568771194751498239306406756200481190682851289499983776563130408664167459965914272754094219068745679110144000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((65404055852649320487792817512785654775980183389359505497058457353478510866769483233623088741567723634583667784521204099127118623708623402239062072334486685183721 : Int) * 500000000000000000000 + (1039720770839917964127 : Int) * 1454188199143405278147798240505626714600609438841087656158243077470177789547707896757650014614737387349884934610313954380585012185244673970998542290692185983549440) * (138682193674412277045039962816775008640347427257641568771194751498239306406756200481190682851289499983776563130408664167459965914272754094219068745679110144000000000000000000000 : Int) = (294618931443408609036221842903044335174206672121309445196483464330670142859796222366790732906436228967381378202507445286844958856810761171441132935831880773253246967849519874201 : Int) * 1454188199143405278147798240505626714600609438841087656158243077470177789547707896757650014614737387349884934610313954380585012185244673970998542290692185983549440 * 500000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS002G038082F00LogY * q11EdgeS002G038082F00LogH0)) + ((2 : Rat) * ((q11EdgeS002G038082F00LogY * q11EdgeS002G038082F00LogP6) / ((1 : Rat) - (q11EdgeS002G038082F00LogY ^ 2))))) + ((q11EdgeS002G038082F00LogUp - q11EdgeS002G038082F00LogDown) / q11EdgeS002G038082F00LogDown)) + ((q11EdgeS002G038082F00LogK : Rat) * L2.hi)) = N3.frac (294618931443408609036221842903044335174206672121309445196483464330670142859796222366790732906436228967381378202507445286844958856810761171441132935831880773253246967849519874201) (138682193674412277045039962816775008640347427257641568771194751498239306406756200481190682851289499983776563130408664167459965914272754094219068745679110144000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (138682193674412277045039962816775008640347427257641568771194751498239306406756200481190682851289499983776563130408664167459965914272754094219068745679110144000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (2335822157856 : Int) * 138682193674412277045039962816775008640347427257641568771194751498239306406756200481190682851289499983776563130408664167459965914272754094219068745679110144000000000000000000000 ≤ (294618931443288025530981302062641418183891130832630552387297143337904144594528650263775313260386149535513856657072971614175486131572766313822628178909280458252674226639338012519 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 65967521254556901081407388417890800872679238849978076614754347681033889709240092150318409857538170191260576360767672272893219395533265219963176186326160373260480219838356127744 rfl
  have hInt114 : (294618931443288025530981302062641418183891130832630552387297143337904144594528650263775313260386149535513856657072971614175486131572766313822628178909280458252674226639338012519 : Int) * 1099511627776 < ((2335822157856 : Int)+1) * 138682193674412277045039962816775008640347427257641568771194751498239306406756200481190682851289499983776563130408664167459965914272754094219068745679110144000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 72714672419855375963632574398884207767668188407663492156440403817205416697516108330872272993751329792515986769640991894566746518739488874255892559352949770739519780161643872255 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS002G038082F00LogY * q11EdgeS002G038082F00LogH0)) - ((2 : Rat) * ((q11EdgeS002G038082F00LogY * q11EdgeS002G038082F00LogP6) / ((1 : Rat) - (q11EdgeS002G038082F00LogY ^ 2))))) + ((q11EdgeS002G038082F00LogK : Rat) * L2.lo))) = N3.frac (2335822157856) 1099511627776 := root129_rdn_cert (2335822157856 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (138682193674412277045039962816775008640347427257641568771194751498239306406756200481190682851289499983776563130408664167459965914272754094219068745679110144000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((2335822157858 : Int)-1) * 138682193674412277045039962816775008640347427257641568771194751498239306406756200481190682851289499983776563130408664167459965914272754094219068745679110144000000000000000000000 < (294618931443408609036221842903044335174206672121309445196483464330670142859796222366790732906436228967381378202507445286844958856810761171441132935831880773253246967849519874201 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 59868293710107509894385713321563422418197964794209668672542669492735030476415504725380331953004572214893302212987967455495776383700031228911584229577135289561935102804257406975 rfl
  have hInt118 : (294618931443408609036221842903044335174206672121309445196483464330670142859796222366790732906436228967381378202507445286844958856810761171441132935831880773253246967849519874201 : Int) * 1099511627776 ≤ (2335822157858 : Int) * 138682193674412277045039962816775008640347427257641568771194751498239306406756200481190682851289499983776563130408664167459965914272754094219068745679110144000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 78813899964304767150654249495211586222149462463431900098652082005504275930340695755810350898284927768883260917420696711964189530572722865307484516101974854438064897195742593024 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS002G038082F00LogY * q11EdgeS002G038082F00LogH0)) + ((2 : Rat) * ((q11EdgeS002G038082F00LogY * q11EdgeS002G038082F00LogP6) / ((1 : Rat) - (q11EdgeS002G038082F00LogY ^ 2))))) + ((q11EdgeS002G038082F00LogUp - q11EdgeS002G038082F00LogDown) / q11EdgeS002G038082F00LogDown)) + ((q11EdgeS002G038082F00LogK : Rat) * L2.hi))) = N3.frac (2335822157858) 1099511627776 := root129_rup_cert (2335822157858 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS002G038082F00LogPositive.lo = N3.frac (72994442433) (34359738368) := rfl
  have hBridge121 : q11EdgeS002G038082F00LogPositive.hi = N3.frac (1167911078929) (549755813888) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (2335822157856 : Int) * 34359738368 = (72994442433 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS002G038082F00LogY * q11EdgeS002G038082F00LogH0)) - ((2 : Rat) * ((q11EdgeS002G038082F00LogY * q11EdgeS002G038082F00LogP6) / ((1 : Rat) - (q11EdgeS002G038082F00LogY ^ 2))))) + ((q11EdgeS002G038082F00LogK : Rat) * L2.lo))) = q11EdgeS002G038082F00LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (2335822157858 : Int) * 549755813888 = (1167911078929 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS002G038082F00LogY * q11EdgeS002G038082F00LogH0)) + ((2 : Rat) * ((q11EdgeS002G038082F00LogY * q11EdgeS002G038082F00LogP6) / ((1 : Rat) - (q11EdgeS002G038082F00LogY ^ 2))))) + ((q11EdgeS002G038082F00LogUp - q11EdgeS002G038082F00LogDown) / q11EdgeS002G038082F00LogDown)) + ((q11EdgeS002G038082F00LogK : Rat) * L2.hi))) = q11EdgeS002G038082F00LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS002G038082F00LogValue : QI := ⟨((72994442433 : Rat) / 34359738368), ((1167911078929 : Rat) / 549755813888)⟩
theorem q11EdgeS002G038082F00LogValue_exact : logI q11EdgeS002G038082F00LogArgument = q11EdgeS002G038082F00LogValue := by
  refine q11LogI082_exact q11EdgeS002G038082F00LogArgument q11EdgeS002G038082F00LogK q11EdgeS002G038082F00LogPositive q11EdgeS002G038082F00LogValue q11EdgeS002G038082F00LogK_exact q11EdgeS002G038082F00LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G038082F00LogArgument = N3.frac (13293153981981058706866423366685584059879481) (1588565309224051698690396527212512025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1588565309224051698690396527212512025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1588565309224051698690396527212512024999999 rfl
  have hInt7 : (0 : Int) * 1588565309224051698690396527212512025000000 < (13293153981981058706866423366685584059879481 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 13293153981981058706866423366685584059879480 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G038082F00LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G038082F00LogPositive.lo = N3.frac (72994442433) (34359738368) := rfl
  have hBridge10 : q11EdgeS002G038082F00LogPositive.hi = N3.frac (1167911078929) (549755813888) := rfl
  have hBridge11 : q11EdgeS002G038082F00LogValue.lo = N3.frac (72994442433) (34359738368) := rfl
  have hBridge12 : q11EdgeS002G038082F00LogValue.hi = N3.frac (1167911078929) (549755813888) := rfl
  have hInt13 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (72994442433 : Int) * 34359738368 = (72994442433 : Int) * 34359738368 := rfl
  have hBridge16 : q11EdgeS002G038082F00LogPositive.lo = q11EdgeS002G038082F00LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1167911078929 : Int) * 549755813888 = (1167911078929 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS002G038082F00LogPositive.hi = q11EdgeS002G038082F00LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G038082F00AtanMagnitude : Rat := ((3636631973751782388309 : Rat) / 260886698525000000000)
def q11EdgeS002G038082F00AtanReduced : Rat := ((260886698525000000000 : Rat) / 3636631973751782388309)
def q11EdgeS002G038082F00AtanRatio : Rat := ((260886698525000000000 : Rat) / 3636631973751782388309)
def q11EdgeS002G038082F00AtanDown : Rat := ((78877368023 : Rat) / 1099511627776)
def q11EdgeS002G038082F00AtanUp : Rat := ((9859671003 : Rat) / 137438953472)
def q11EdgeS002G038082F00AtanIndex : Nat := 0
theorem q11EdgeS002G038082F00AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G038082F00AtanArgument = q11EdgeS002G038082F00AtanMagnitude := by
  have hBridge1 : q11EdgeS002G038082F00AtanArgument = N3.frac (3636631973751782388309) (260886698525000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (260886698525000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 260886698524999999999 rfl
  have hInt5 : (0 : Int) * 260886698525000000000 ≤ (3636631973751782388309 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3636631973751782388309 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G038082F00AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G038082F00AtanMagnitude = N3.frac (3636631973751782388309) (260886698525000000000) := rfl
  have hInt8 : (260886698525000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (260886698525000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (3636631973751782388309 : Int) * 260886698525000000000 = (3636631973751782388309 : Int) * 260886698525000000000 := rfl
  have hBridge11 : q11EdgeS002G038082F00AtanArgument = q11EdgeS002G038082F00AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G038082F00AtanReduced_exact : q11AtanPArg082 q11EdgeS002G038082F00AtanMagnitude = q11EdgeS002G038082F00AtanReduced := by
  have hBridge1 : q11EdgeS002G038082F00AtanMagnitude = N3.frac (3636631973751782388309) (260886698525000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (260886698525000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 260886698524999999999 rfl
  have hInt5 : (1 : Int) * 260886698525000000000 < (3636631973751782388309 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3375745275226782388308 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G038082F00AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (260886698525000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (3636631973751782388309 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (3636631973751782388309 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 260886698525000000000 * (3636631973751782388309 : Int) = (260886698525000000000 : Int) * 1 * (3636631973751782388309 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G038082F00AtanMagnitude) = N3.frac (260886698525000000000) (3636631973751782388309) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G038082F00AtanReduced = N3.frac (260886698525000000000) (3636631973751782388309) := rfl
  have hInt14 : (3636631973751782388309 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3636631973751782388309 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (260886698525000000000 : Int) * 3636631973751782388309 = (260886698525000000000 : Int) * 3636631973751782388309 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G038082F00AtanMagnitude) = q11EdgeS002G038082F00AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G038082F00AtanIndex_exact : atIdx q11EdgeS002G038082F00AtanReduced = q11EdgeS002G038082F00AtanIndex := by
  have hBridge1 : q11EdgeS002G038082F00AtanReduced = N3.frac (260886698525000000000) (3636631973751782388309) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (3636631973751782388309 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3636631973751782388308 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (260886698525000000000 : Int) * 8 < (1 : Int) * 3636631973751782388309 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1549538385551782388308 rfl
  have hBridge13 : q11EdgeS002G038082F00AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS002G038082F00AtanIndex]
theorem q11EdgeS002G038082F00AtanRatio_exact : (q11EdgeS002G038082F00AtanReduced - (q11EdgeS002G038082F00AtanIndex : Rat) / 4) / (1 + q11EdgeS002G038082F00AtanReduced * ((q11EdgeS002G038082F00AtanIndex : Rat) / 4)) = q11EdgeS002G038082F00AtanRatio := by
  have hBridge1 : q11EdgeS002G038082F00AtanReduced = N3.frac (260886698525000000000) (3636631973751782388309) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS002G038082F00AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS002G038082F00AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS002G038082F00AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G038082F00AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (3636631973751782388309 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3636631973751782388309 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((260886698525000000000 : Int) * 1 - (0 : Int) * 3636631973751782388309) * (3636631973751782388309 : Int) = (260886698525000000000 : Int) * 3636631973751782388309 * 1 := rfl
  have hBridge16 : (q11EdgeS002G038082F00AtanReduced - ((q11EdgeS002G038082F00AtanIndex : Rat) / (4 : Rat))) = N3.frac (260886698525000000000) (3636631973751782388309) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (3636631973751782388309 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (260886698525000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3636631973751782388309 * 1 := rfl
  have hBridge22 : (q11EdgeS002G038082F00AtanReduced * ((q11EdgeS002G038082F00AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G038082F00AtanReduced * ((q11EdgeS002G038082F00AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (3636631973751782388309 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3636631973751782388309 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (260886698525000000000 : Int) * 1 * (3636631973751782388309 : Int) = (260886698525000000000 : Int) * 3636631973751782388309 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G038082F00AtanReduced - ((q11EdgeS002G038082F00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G038082F00AtanReduced * ((q11EdgeS002G038082F00AtanIndex : Rat) / (4 : Rat))))) = N3.frac (260886698525000000000) (3636631973751782388309) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G038082F00AtanRatio = N3.frac (260886698525000000000) (3636631973751782388309) := rfl
  have hInt35 : (3636631973751782388309 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (3636631973751782388309 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (260886698525000000000 : Int) * 3636631973751782388309 = (260886698525000000000 : Int) * 3636631973751782388309 := rfl
  have hBridge38 : ((q11EdgeS002G038082F00AtanReduced - ((q11EdgeS002G038082F00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G038082F00AtanReduced * ((q11EdgeS002G038082F00AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G038082F00AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G038082F00AtanDown_exact : rdn q11EdgeS002G038082F00AtanRatio = q11EdgeS002G038082F00AtanDown := by
  have hBridge1 : q11EdgeS002G038082F00AtanRatio = N3.frac (260886698525000000000) (3636631973751782388309) := rfl
  have hInt2 : 0 < (3636631973751782388309 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (78877368023 : Int) * 3636631973751782388309 ≤ (260886698525000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2501112735541114356893 rfl
  have hInt4 : (260886698525000000000 : Int) * 1099511627776 < ((78877368023 : Int)+1) * 3636631973751782388309 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1135519238210668031415 rfl
  have hBridge5 : (rdn q11EdgeS002G038082F00AtanRatio) = N3.frac (78877368023) 1099511627776 := root129_rdn_cert (78877368023 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G038082F00AtanDown = N3.frac (78877368023) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (78877368023 : Int) * 1099511627776 = (78877368023 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G038082F00AtanRatio) = q11EdgeS002G038082F00AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G038082F00AtanUp_exact : rup q11EdgeS002G038082F00AtanRatio = q11EdgeS002G038082F00AtanUp := by
  have hBridge1 : q11EdgeS002G038082F00AtanRatio = N3.frac (260886698525000000000) (3636631973751782388309) := rfl
  have hInt2 : 0 < (3636631973751782388309 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((78877368024 : Int)-1) * 3636631973751782388309 < (260886698525000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2501112735541114356892 rfl
  have hInt4 : (260886698525000000000 : Int) * 1099511627776 ≤ (78877368024 : Int) * 3636631973751782388309 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1135519238210668031416 rfl
  have hBridge5 : (rup q11EdgeS002G038082F00AtanRatio) = N3.frac (78877368024) 1099511627776 := root129_rup_cert (78877368024 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G038082F00AtanUp = N3.frac (9859671003) (137438953472) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (78877368024 : Int) * 137438953472 = (9859671003 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G038082F00AtanRatio) = q11EdgeS002G038082F00AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G038082F00AtanH0 : Rat := ((8932193861609305183301035463219824466391296920704010964204425683687902254597582560940418175752544458455474177669953337316053 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS002G038082F00AtanH1 : Rat := ((2459474987827295975477469821026414076220077677402932189311799613368678262795823523594958569098487803 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS002G038082F00AtanH2 : Rat := ((1219941953263171472252661516178221388286557504683469349476868334355712975413 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS002G038082F00AtanH3 : Rat := ((144111945230344074991543392251036742207383731373599 : Rat) / (693 * 2 ^ 160))
def q11EdgeS002G038082F00AtanH4 : Rat := ((13242189263084798875411175 : Rat) / (99 * 2 ^ 80))
def q11EdgeS002G038082F00AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G038082F00AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G038082F00AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G038082F00AtanP1 : Rat := ((6221639186235782928529 : Rat) / (1 * 2 ^ 80))
def q11EdgeS002G038082F00AtanP2 : Rat := ((38708794163704655211107321064173711522103841 : Rat) / (1 * 2 ^ 160))
def q11EdgeS002G038082F00AtanP3 : Rat := ((240832150620839854639788958229851489206403688772970299746219379889 : Rat) / (1 * 2 ^ 240))
def q11EdgeS002G038082F00AtanP4 : Rat := ((1498370745608055577614773743717449329184969672238697970394323565162125281240322786953281 : Rat) / (1 * 2 ^ 320))
def q11EdgeS002G038082F00AtanP5 : Rat := ((9322322146384406221375589345339808068336057872975258336274480843957405243917984794081693673018361547685053649 : Rat) / (1 * 2 ^ 400))
def q11EdgeS002G038082F00AtanP6 : Rat := ((58000124772658894382617825822664939898356093344261735954855808367458861145399410847157810261939981864085497205633196543923697652321 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS002G038082F00AtanH6_exact : hsum (-q11EdgeS002G038082F00AtanDown ^ 2) 6 0 = q11EdgeS002G038082F00AtanH6 := by
  have hBridge1 : q11EdgeS002G038082F00AtanDown = N3.frac (78877368023) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (78877368023 : Int) * (78877368023 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6221639186235782928529 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G038082F00AtanDown * q11EdgeS002G038082F00AtanDown) = N3.frac (6221639186235782928529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G038082F00AtanDown ^ 2) = (q11EdgeS002G038082F00AtanDown * q11EdgeS002G038082F00AtanDown) := pow_two q11EdgeS002G038082F00AtanDown
  have hBridge8 : (q11EdgeS002G038082F00AtanDown ^ 2) = N3.frac (6221639186235782928529) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G038082F00AtanDown ^ 2)) = N3.frac (-6221639186235782928529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6221639186235782928529) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G038082F00AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G038082F00AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G038082F00AtanH5_exact : hsum (-q11EdgeS002G038082F00AtanDown ^ 2) 5 1 = q11EdgeS002G038082F00AtanH5 := by
  have hBridge1 : q11EdgeS002G038082F00AtanDown = N3.frac (78877368023) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (78877368023 : Int) * (78877368023 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6221639186235782928529 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G038082F00AtanDown * q11EdgeS002G038082F00AtanDown) = N3.frac (6221639186235782928529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G038082F00AtanDown ^ 2) = (q11EdgeS002G038082F00AtanDown * q11EdgeS002G038082F00AtanDown) := pow_two q11EdgeS002G038082F00AtanDown
  have hBridge8 : (q11EdgeS002G038082F00AtanDown ^ 2) = N3.frac (6221639186235782928529) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G038082F00AtanDown ^ 2)) = N3.frac (-6221639186235782928529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6221639186235782928529) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G038082F00AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G038082F00AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-6221639186235782928529 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G038082F00AtanDown ^ 2)) * q11EdgeS002G038082F00AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G038082F00AtanDown ^ 2)) * q11EdgeS002G038082F00AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G038082F00AtanDown ^ 2)) * q11EdgeS002G038082F00AtanH6)) = q11EdgeS002G038082F00AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G038082F00AtanDown ^ 2) 5 0 q11EdgeS002G038082F00AtanH6 q11EdgeS002G038082F00AtanH5 q11EdgeS002G038082F00AtanH6_exact hBridge33
private theorem root158SharedFracBridge_9667d0e390f7fd7d : q11EdgeS002G038082F00AtanH4 = N3.frac (13242189263084798875411175) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS002G038082F00AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G038082F00AtanH4_exact : hsum (-q11EdgeS002G038082F00AtanDown ^ 2) 4 2 = q11EdgeS002G038082F00AtanH4 := by
  have hBridge1 : q11EdgeS002G038082F00AtanDown = N3.frac (78877368023) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (78877368023 : Int) * (78877368023 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6221639186235782928529 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G038082F00AtanDown * q11EdgeS002G038082F00AtanDown) = N3.frac (6221639186235782928529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G038082F00AtanDown ^ 2) = (q11EdgeS002G038082F00AtanDown * q11EdgeS002G038082F00AtanDown) := pow_two q11EdgeS002G038082F00AtanDown
  have hBridge8 : (q11EdgeS002G038082F00AtanDown ^ 2) = N3.frac (6221639186235782928529) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G038082F00AtanDown ^ 2)) = N3.frac (-6221639186235782928529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6221639186235782928529) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G038082F00AtanH4 = N3.frac (13242189263084798875411175) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_9667d0e390f7fd7d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G038082F00AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-6221639186235782928529 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-6221639186235782928529 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G038082F00AtanDown ^ 2)) * q11EdgeS002G038082F00AtanH5) = N3.frac (-6221639186235782928529) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-6221639186235782928529 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13242189263084798875411175 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G038082F00AtanDown ^ 2)) * q11EdgeS002G038082F00AtanH5)) = N3.frac (13242189263084798875411175) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13242189263084798875411175 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13242189263084798875411175 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G038082F00AtanDown ^ 2)) * q11EdgeS002G038082F00AtanH5)) = q11EdgeS002G038082F00AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G038082F00AtanDown ^ 2) 4 1 q11EdgeS002G038082F00AtanH5 q11EdgeS002G038082F00AtanH4 q11EdgeS002G038082F00AtanH5_exact hBridge33
private theorem root158SharedFracBridge_00853311c9bc8f29 : q11EdgeS002G038082F00AtanH3 = N3.frac (144111945230344074991543392251036742207383731373599) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS002G038082F00AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G038082F00AtanH3_exact : hsum (-q11EdgeS002G038082F00AtanDown ^ 2) 3 3 = q11EdgeS002G038082F00AtanH3 := by
  have hBridge1 : q11EdgeS002G038082F00AtanDown = N3.frac (78877368023) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (78877368023 : Int) * (78877368023 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6221639186235782928529 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G038082F00AtanDown * q11EdgeS002G038082F00AtanDown) = N3.frac (6221639186235782928529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G038082F00AtanDown ^ 2) = (q11EdgeS002G038082F00AtanDown * q11EdgeS002G038082F00AtanDown) := pow_two q11EdgeS002G038082F00AtanDown
  have hBridge8 : (q11EdgeS002G038082F00AtanDown ^ 2) = N3.frac (6221639186235782928529) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G038082F00AtanDown ^ 2)) = N3.frac (-6221639186235782928529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6221639186235782928529) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G038082F00AtanH3 = N3.frac (144111945230344074991543392251036742207383731373599) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_00853311c9bc8f29
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G038082F00AtanH4 = N3.frac (13242189263084798875411175) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_9667d0e390f7fd7d
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-6221639186235782928529 : Int) * (13242189263084798875411175 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-82388123630759130088772312553610962650512911575 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G038082F00AtanDown ^ 2)) * q11EdgeS002G038082F00AtanH4) = N3.frac (-82388123630759130088772312553610962650512911575) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-82388123630759130088772312553610962650512911575 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144111945230344074991543392251036742207383731373599 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G038082F00AtanDown ^ 2)) * q11EdgeS002G038082F00AtanH4)) = N3.frac (144111945230344074991543392251036742207383731373599) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144111945230344074991543392251036742207383731373599 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144111945230344074991543392251036742207383731373599 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G038082F00AtanDown ^ 2)) * q11EdgeS002G038082F00AtanH4)) = q11EdgeS002G038082F00AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G038082F00AtanDown ^ 2) 3 2 q11EdgeS002G038082F00AtanH4 q11EdgeS002G038082F00AtanH3 q11EdgeS002G038082F00AtanH4_exact hBridge33
private theorem root158SharedFracBridge_fec484d8dabec850 : q11EdgeS002G038082F00AtanH2 = N3.frac (1219941953263171472252661516178221388286557504683469349476868334355712975413) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS002G038082F00AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G038082F00AtanH2_exact : hsum (-q11EdgeS002G038082F00AtanDown ^ 2) 2 4 = q11EdgeS002G038082F00AtanH2 := by
  have hBridge1 : q11EdgeS002G038082F00AtanDown = N3.frac (78877368023) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (78877368023 : Int) * (78877368023 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6221639186235782928529 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G038082F00AtanDown * q11EdgeS002G038082F00AtanDown) = N3.frac (6221639186235782928529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G038082F00AtanDown ^ 2) = (q11EdgeS002G038082F00AtanDown * q11EdgeS002G038082F00AtanDown) := pow_two q11EdgeS002G038082F00AtanDown
  have hBridge8 : (q11EdgeS002G038082F00AtanDown ^ 2) = N3.frac (6221639186235782928529) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G038082F00AtanDown ^ 2)) = N3.frac (-6221639186235782928529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6221639186235782928529) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G038082F00AtanH2 = N3.frac (1219941953263171472252661516178221388286557504683469349476868334355712975413) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_fec484d8dabec850
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G038082F00AtanH3 = N3.frac (144111945230344074991543392251036742207383731373599) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_00853311c9bc8f29
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-6221639186235782928529 : Int) * (144111945230344074991543392251036742207383731373599 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-896612525649773629712730367324228636377767170266917700280952628014505871 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G038082F00AtanDown ^ 2)) * q11EdgeS002G038082F00AtanH3) = N3.frac (-896612525649773629712730367324228636377767170266917700280952628014505871) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-896612525649773629712730367324228636377767170266917700280952628014505871 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1219941953263171472252661516178221388286557504683469349476868334355712975413 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G038082F00AtanDown ^ 2)) * q11EdgeS002G038082F00AtanH3)) = N3.frac (1219941953263171472252661516178221388286557504683469349476868334355712975413) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1219941953263171472252661516178221388286557504683469349476868334355712975413 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1219941953263171472252661516178221388286557504683469349476868334355712975413 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G038082F00AtanDown ^ 2)) * q11EdgeS002G038082F00AtanH3)) = q11EdgeS002G038082F00AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G038082F00AtanDown ^ 2) 2 3 q11EdgeS002G038082F00AtanH3 q11EdgeS002G038082F00AtanH2 q11EdgeS002G038082F00AtanH3_exact hBridge33
private theorem root158SharedFracBridge_9d4e09bf7a1fe2e0 : q11EdgeS002G038082F00AtanH1 = N3.frac (2459474987827295975477469821026414076220077677402932189311799613368678262795823523594958569098487803) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS002G038082F00AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G038082F00AtanH1_exact : hsum (-q11EdgeS002G038082F00AtanDown ^ 2) 1 5 = q11EdgeS002G038082F00AtanH1 := by
  have hBridge1 : q11EdgeS002G038082F00AtanDown = N3.frac (78877368023) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (78877368023 : Int) * (78877368023 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6221639186235782928529 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G038082F00AtanDown * q11EdgeS002G038082F00AtanDown) = N3.frac (6221639186235782928529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G038082F00AtanDown ^ 2) = (q11EdgeS002G038082F00AtanDown * q11EdgeS002G038082F00AtanDown) := pow_two q11EdgeS002G038082F00AtanDown
  have hBridge8 : (q11EdgeS002G038082F00AtanDown ^ 2) = N3.frac (6221639186235782928529) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G038082F00AtanDown ^ 2)) = N3.frac (-6221639186235782928529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6221639186235782928529) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G038082F00AtanH1 = N3.frac (2459474987827295975477469821026414076220077677402932189311799613368678262795823523594958569098487803) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_9d4e09bf7a1fe2e0
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G038082F00AtanH2 = N3.frac (1219941953263171472252661516178221388286557504683469349476868334355712975413) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_fec484d8dabec850
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-6221639186235782928529 : Int) * (1219941953263171472252661516178221388286557504683469349476868334355712975413 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-7590038661355169688780249599418616146046045919001759977033443665985520480816311681562641313257477 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G038082F00AtanDown ^ 2)) * q11EdgeS002G038082F00AtanH2) = N3.frac (-7590038661355169688780249599418616146046045919001759977033443665985520480816311681562641313257477) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-7590038661355169688780249599418616146046045919001759977033443665985520480816311681562641313257477 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2459474987827295975477469821026414076220077677402932189311799613368678262795823523594958569098487803 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G038082F00AtanDown ^ 2)) * q11EdgeS002G038082F00AtanH2)) = N3.frac (2459474987827295975477469821026414076220077677402932189311799613368678262795823523594958569098487803) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2459474987827295975477469821026414076220077677402932189311799613368678262795823523594958569098487803 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2459474987827295975477469821026414076220077677402932189311799613368678262795823523594958569098487803 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G038082F00AtanDown ^ 2)) * q11EdgeS002G038082F00AtanH2)) = q11EdgeS002G038082F00AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G038082F00AtanDown ^ 2) 1 4 q11EdgeS002G038082F00AtanH2 q11EdgeS002G038082F00AtanH1 q11EdgeS002G038082F00AtanH2_exact hBridge33
private theorem root158SharedFracBridge_fcf938da9a0eb00a : q11EdgeS002G038082F00AtanH0 = N3.frac (8932193861609305183301035463219824466391296920704010964204425683687902254597582560940418175752544458455474177669953337316053) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS002G038082F00AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G038082F00AtanH0_exact : hsum (-q11EdgeS002G038082F00AtanDown ^ 2) 0 6 = q11EdgeS002G038082F00AtanH0 := by
  have hBridge1 : q11EdgeS002G038082F00AtanDown = N3.frac (78877368023) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (78877368023 : Int) * (78877368023 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6221639186235782928529 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G038082F00AtanDown * q11EdgeS002G038082F00AtanDown) = N3.frac (6221639186235782928529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G038082F00AtanDown ^ 2) = (q11EdgeS002G038082F00AtanDown * q11EdgeS002G038082F00AtanDown) := pow_two q11EdgeS002G038082F00AtanDown
  have hBridge8 : (q11EdgeS002G038082F00AtanDown ^ 2) = N3.frac (6221639186235782928529) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G038082F00AtanDown ^ 2)) = N3.frac (-6221639186235782928529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6221639186235782928529) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G038082F00AtanH0 = N3.frac (8932193861609305183301035463219824466391296920704010964204425683687902254597582560940418175752544458455474177669953337316053) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_fcf938da9a0eb00a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G038082F00AtanH1 = N3.frac (2459474987827295975477469821026414076220077677402932189311799613368678262795823523594958569098487803) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_9d4e09bf7a1fe2e0
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-6221639186235782928529 : Int) * (2459474987827295975477469821026414076220077677402932189311799613368678262795823523594958569098487803 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-15301965961833079856724467770611678161133651449248507753808986725441755690772178451302973363133127469930313215616727231787 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G038082F00AtanDown ^ 2)) * q11EdgeS002G038082F00AtanH1) = N3.frac (-15301965961833079856724467770611678161133651449248507753808986725441755690772178451302973363133127469930313215616727231787) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-15301965961833079856724467770611678161133651449248507753808986725441755690772178451302973363133127469930313215616727231787 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8932193861609305183301035463219824466391296920704010964204425683687902254597582560940418175752544458455474177669953337316053 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G038082F00AtanDown ^ 2)) * q11EdgeS002G038082F00AtanH1)) = N3.frac (8932193861609305183301035463219824466391296920704010964204425683687902254597582560940418175752544458455474177669953337316053) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8932193861609305183301035463219824466391296920704010964204425683687902254597582560940418175752544458455474177669953337316053 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8932193861609305183301035463219824466391296920704010964204425683687902254597582560940418175752544458455474177669953337316053 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G038082F00AtanDown ^ 2)) * q11EdgeS002G038082F00AtanH1)) = q11EdgeS002G038082F00AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G038082F00AtanDown ^ 2) 0 5 q11EdgeS002G038082F00AtanH1 q11EdgeS002G038082F00AtanH0 q11EdgeS002G038082F00AtanH1_exact hBridge33
theorem q11EdgeS002G038082F00AtanP0_exact : (q11EdgeS002G038082F00AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G038082F00AtanP0 := by
  have hBridge1 : q11EdgeS002G038082F00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G038082F00AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_58ffb938c86a58c2 : q11EdgeS002G038082F00AtanP1 = N3.frac (6221639186235782928529) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS002G038082F00AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G038082F00AtanP1_exact : (q11EdgeS002G038082F00AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G038082F00AtanP1 := by
  have hBridge1 : q11EdgeS002G038082F00AtanP1 = N3.frac (6221639186235782928529) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_58ffb938c86a58c2
  have hBridge2 : q11EdgeS002G038082F00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G038082F00AtanDown = N3.frac (78877368023) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (78877368023 : Int) * (78877368023 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6221639186235782928529 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G038082F00AtanDown * q11EdgeS002G038082F00AtanDown) = N3.frac (6221639186235782928529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G038082F00AtanDown ^ 2) = (q11EdgeS002G038082F00AtanDown * q11EdgeS002G038082F00AtanDown) := pow_two q11EdgeS002G038082F00AtanDown
  have hBridge10 : (q11EdgeS002G038082F00AtanDown ^ 2) = N3.frac (6221639186235782928529) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (6221639186235782928529 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6221639186235782928529 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G038082F00AtanP0 * (q11EdgeS002G038082F00AtanDown ^ 2)) = N3.frac (6221639186235782928529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (6221639186235782928529 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (6221639186235782928529 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G038082F00AtanP0 * (q11EdgeS002G038082F00AtanDown ^ 2)) = q11EdgeS002G038082F00AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G038082F00AtanDown ^ 2) 0 q11EdgeS002G038082F00AtanP0 q11EdgeS002G038082F00AtanP1 q11EdgeS002G038082F00AtanP0_exact hBridge19
private theorem root158SharedFracBridge_bea9164e04f06ae9 : q11EdgeS002G038082F00AtanP2 = N3.frac (38708794163704655211107321064173711522103841) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS002G038082F00AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G038082F00AtanP2_exact : (q11EdgeS002G038082F00AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G038082F00AtanP2 := by
  have hBridge1 : q11EdgeS002G038082F00AtanP2 = N3.frac (38708794163704655211107321064173711522103841) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_bea9164e04f06ae9
  have hBridge2 : q11EdgeS002G038082F00AtanP1 = N3.frac (6221639186235782928529) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_58ffb938c86a58c2
  have hBridge3 : q11EdgeS002G038082F00AtanDown = N3.frac (78877368023) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (78877368023 : Int) * (78877368023 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6221639186235782928529 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G038082F00AtanDown * q11EdgeS002G038082F00AtanDown) = N3.frac (6221639186235782928529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G038082F00AtanDown ^ 2) = (q11EdgeS002G038082F00AtanDown * q11EdgeS002G038082F00AtanDown) := pow_two q11EdgeS002G038082F00AtanDown
  have hBridge10 : (q11EdgeS002G038082F00AtanDown ^ 2) = N3.frac (6221639186235782928529) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (6221639186235782928529 : Int) * (6221639186235782928529 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (38708794163704655211107321064173711522103841 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G038082F00AtanP1 * (q11EdgeS002G038082F00AtanDown ^ 2)) = N3.frac (38708794163704655211107321064173711522103841) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (38708794163704655211107321064173711522103841 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (38708794163704655211107321064173711522103841 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G038082F00AtanP1 * (q11EdgeS002G038082F00AtanDown ^ 2)) = q11EdgeS002G038082F00AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G038082F00AtanDown ^ 2) 1 q11EdgeS002G038082F00AtanP1 q11EdgeS002G038082F00AtanP2 q11EdgeS002G038082F00AtanP1_exact hBridge19
private theorem root158SharedFracBridge_7eca3583df8cbe4b : q11EdgeS002G038082F00AtanP3 = N3.frac (240832150620839854639788958229851489206403688772970299746219379889) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS002G038082F00AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G038082F00AtanP3_exact : (q11EdgeS002G038082F00AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G038082F00AtanP3 := by
  have hBridge1 : q11EdgeS002G038082F00AtanP3 = N3.frac (240832150620839854639788958229851489206403688772970299746219379889) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_7eca3583df8cbe4b
  have hBridge2 : q11EdgeS002G038082F00AtanP2 = N3.frac (38708794163704655211107321064173711522103841) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_bea9164e04f06ae9
  have hBridge3 : q11EdgeS002G038082F00AtanDown = N3.frac (78877368023) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (78877368023 : Int) * (78877368023 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6221639186235782928529 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G038082F00AtanDown * q11EdgeS002G038082F00AtanDown) = N3.frac (6221639186235782928529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G038082F00AtanDown ^ 2) = (q11EdgeS002G038082F00AtanDown * q11EdgeS002G038082F00AtanDown) := pow_two q11EdgeS002G038082F00AtanDown
  have hBridge10 : (q11EdgeS002G038082F00AtanDown ^ 2) = N3.frac (6221639186235782928529) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (38708794163704655211107321064173711522103841 : Int) * (6221639186235782928529 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (240832150620839854639788958229851489206403688772970299746219379889 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G038082F00AtanP2 * (q11EdgeS002G038082F00AtanDown ^ 2)) = N3.frac (240832150620839854639788958229851489206403688772970299746219379889) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (240832150620839854639788958229851489206403688772970299746219379889 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (240832150620839854639788958229851489206403688772970299746219379889 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G038082F00AtanP2 * (q11EdgeS002G038082F00AtanDown ^ 2)) = q11EdgeS002G038082F00AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G038082F00AtanDown ^ 2) 2 q11EdgeS002G038082F00AtanP2 q11EdgeS002G038082F00AtanP3 q11EdgeS002G038082F00AtanP2_exact hBridge19
private theorem root158SharedFracBridge_4e377d492ea94ec0 : q11EdgeS002G038082F00AtanP4 = N3.frac (1498370745608055577614773743717449329184969672238697970394323565162125281240322786953281) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS002G038082F00AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G038082F00AtanP4_exact : (q11EdgeS002G038082F00AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G038082F00AtanP4 := by
  have hBridge1 : q11EdgeS002G038082F00AtanP4 = N3.frac (1498370745608055577614773743717449329184969672238697970394323565162125281240322786953281) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_4e377d492ea94ec0
  have hBridge2 : q11EdgeS002G038082F00AtanP3 = N3.frac (240832150620839854639788958229851489206403688772970299746219379889) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_7eca3583df8cbe4b
  have hBridge3 : q11EdgeS002G038082F00AtanDown = N3.frac (78877368023) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (78877368023 : Int) * (78877368023 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6221639186235782928529 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G038082F00AtanDown * q11EdgeS002G038082F00AtanDown) = N3.frac (6221639186235782928529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G038082F00AtanDown ^ 2) = (q11EdgeS002G038082F00AtanDown * q11EdgeS002G038082F00AtanDown) := pow_two q11EdgeS002G038082F00AtanDown
  have hBridge10 : (q11EdgeS002G038082F00AtanDown ^ 2) = N3.frac (6221639186235782928529) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (240832150620839854639788958229851489206403688772970299746219379889 : Int) * (6221639186235782928529 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (1498370745608055577614773743717449329184969672238697970394323565162125281240322786953281 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G038082F00AtanP3 * (q11EdgeS002G038082F00AtanDown ^ 2)) = N3.frac (1498370745608055577614773743717449329184969672238697970394323565162125281240322786953281) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1498370745608055577614773743717449329184969672238697970394323565162125281240322786953281 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (1498370745608055577614773743717449329184969672238697970394323565162125281240322786953281 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G038082F00AtanP3 * (q11EdgeS002G038082F00AtanDown ^ 2)) = q11EdgeS002G038082F00AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G038082F00AtanDown ^ 2) 3 q11EdgeS002G038082F00AtanP3 q11EdgeS002G038082F00AtanP4 q11EdgeS002G038082F00AtanP3_exact hBridge19
private theorem root158SharedFracBridge_301eccc751466024 : q11EdgeS002G038082F00AtanP5 = N3.frac (9322322146384406221375589345339808068336057872975258336274480843957405243917984794081693673018361547685053649) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS002G038082F00AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G038082F00AtanP5_exact : (q11EdgeS002G038082F00AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G038082F00AtanP5 := by
  have hBridge1 : q11EdgeS002G038082F00AtanP5 = N3.frac (9322322146384406221375589345339808068336057872975258336274480843957405243917984794081693673018361547685053649) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_301eccc751466024
  have hBridge2 : q11EdgeS002G038082F00AtanP4 = N3.frac (1498370745608055577614773743717449329184969672238697970394323565162125281240322786953281) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_4e377d492ea94ec0
  have hBridge3 : q11EdgeS002G038082F00AtanDown = N3.frac (78877368023) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (78877368023 : Int) * (78877368023 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6221639186235782928529 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G038082F00AtanDown * q11EdgeS002G038082F00AtanDown) = N3.frac (6221639186235782928529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G038082F00AtanDown ^ 2) = (q11EdgeS002G038082F00AtanDown * q11EdgeS002G038082F00AtanDown) := pow_two q11EdgeS002G038082F00AtanDown
  have hBridge10 : (q11EdgeS002G038082F00AtanDown ^ 2) = N3.frac (6221639186235782928529) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1498370745608055577614773743717449329184969672238697970394323565162125281240322786953281 : Int) * (6221639186235782928529 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (9322322146384406221375589345339808068336057872975258336274480843957405243917984794081693673018361547685053649 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G038082F00AtanP4 * (q11EdgeS002G038082F00AtanDown ^ 2)) = N3.frac (9322322146384406221375589345339808068336057872975258336274480843957405243917984794081693673018361547685053649) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (9322322146384406221375589345339808068336057872975258336274480843957405243917984794081693673018361547685053649 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (9322322146384406221375589345339808068336057872975258336274480843957405243917984794081693673018361547685053649 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G038082F00AtanP4 * (q11EdgeS002G038082F00AtanDown ^ 2)) = q11EdgeS002G038082F00AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G038082F00AtanDown ^ 2) 4 q11EdgeS002G038082F00AtanP4 q11EdgeS002G038082F00AtanP5 q11EdgeS002G038082F00AtanP4_exact hBridge19
private theorem root158SharedFracBridge_95a92e556b9d609d : q11EdgeS002G038082F00AtanP6 = N3.frac (58000124772658894382617825822664939898356093344261735954855808367458861145399410847157810261939981864085497205633196543923697652321) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS002G038082F00AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G038082F00AtanP6_exact : (q11EdgeS002G038082F00AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G038082F00AtanP6 := by
  have hBridge1 : q11EdgeS002G038082F00AtanP6 = N3.frac (58000124772658894382617825822664939898356093344261735954855808367458861145399410847157810261939981864085497205633196543923697652321) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_95a92e556b9d609d
  have hBridge2 : q11EdgeS002G038082F00AtanP5 = N3.frac (9322322146384406221375589345339808068336057872975258336274480843957405243917984794081693673018361547685053649) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_301eccc751466024
  have hBridge3 : q11EdgeS002G038082F00AtanDown = N3.frac (78877368023) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (78877368023 : Int) * (78877368023 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6221639186235782928529 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G038082F00AtanDown * q11EdgeS002G038082F00AtanDown) = N3.frac (6221639186235782928529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G038082F00AtanDown ^ 2) = (q11EdgeS002G038082F00AtanDown * q11EdgeS002G038082F00AtanDown) := pow_two q11EdgeS002G038082F00AtanDown
  have hBridge10 : (q11EdgeS002G038082F00AtanDown ^ 2) = N3.frac (6221639186235782928529) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (9322322146384406221375589345339808068336057872975258336274480843957405243917984794081693673018361547685053649 : Int) * (6221639186235782928529 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (58000124772658894382617825822664939898356093344261735954855808367458861145399410847157810261939981864085497205633196543923697652321 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G038082F00AtanP5 * (q11EdgeS002G038082F00AtanDown ^ 2)) = N3.frac (58000124772658894382617825822664939898356093344261735954855808367458861145399410847157810261939981864085497205633196543923697652321) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (58000124772658894382617825822664939898356093344261735954855808367458861145399410847157810261939981864085497205633196543923697652321 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (58000124772658894382617825822664939898356093344261735954855808367458861145399410847157810261939981864085497205633196543923697652321 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G038082F00AtanP5 * (q11EdgeS002G038082F00AtanDown ^ 2)) = q11EdgeS002G038082F00AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G038082F00AtanDown ^ 2) 5 q11EdgeS002G038082F00AtanP5 q11EdgeS002G038082F00AtanP6 q11EdgeS002G038082F00AtanP5_exact hBridge19
def q11EdgeS002G038082F00AtanSeries : QI := ⟨((11072700584586090463730221412070267257006461943886293623970001415610199997473808923455345268563911526740218091045112680574555706737694533386562764789669638864977 : Rat) / (45045 * 2 ^ 520)), ((11072700584726741331216711697571157106115492631103268171248171860825961008449603552993258206326004755361201964518644544409012387943545096312042486616288200327087 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS002G038082F00AtanShifted : QI := ⟨((11072700584586090463730221412070267257006461943886293623970001415610199997473808923455345268563911526740218091045112680574555706737694533386562764789669638864977 : Rat) / (45045 * 2 ^ 520)), ((11072700584726741331216711697571157106115492631103268171248171860825961008449603552993258206326004755361201964518644544409012387943545096312042486616288200327087 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS002G038082F00AtanPositive : QI := ⟨((4421079592473892192024548412737936466553056274259787941978248988130659123272212479550627855221320458209299744233257360817603925902471453102568625668453087546823528898821780557 : Rat) / (859165191650390625 * 2 ^ 520)), ((4421079592476574894437335894274846488061033378274251899592345147645146370575054212450016071611977153971755410222322910952393153618391399793150617278030965583579157346562968499 : Rat) / (859165191650390625 * 2 ^ 520))⟩
def q11EdgeS002G038082F00AtanValue : QI := ⟨((206045794233 : Rat) / 137438953472), ((824183176933 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_b735baba7a8375a2 : q11EdgeS002G038082F00AtanSeries.lo = N3.frac (11072700584586090463730221412070267257006461943886293623970001415610199997473808923455345268563911526740218091045112680574555706737694533386562764789669638864977) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G038082F00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_81cfa2652b19dc99 : q11EdgeS002G038082F00AtanSeries.hi = N3.frac (11072700584726741331216711697571157106115492631103268171248171860825961008449603552993258206326004755361201964518644544409012387943545096312042486616288200327087) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G038082F00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G038082F00AtanSeries_exact : atser q11EdgeS002G038082F00AtanRatio = q11EdgeS002G038082F00AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G038082F00AtanRatio q11EdgeS002G038082F00AtanDown q11EdgeS002G038082F00AtanUp q11EdgeS002G038082F00AtanH0 q11EdgeS002G038082F00AtanP6 q11EdgeS002G038082F00AtanSeries
    q11EdgeS002G038082F00AtanDown_exact q11EdgeS002G038082F00AtanUp_exact q11EdgeS002G038082F00AtanH0_exact q11EdgeS002G038082F00AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G038082F00AtanDown = N3.frac (78877368023) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G038082F00AtanUp = N3.frac (9859671003) (137438953472) := rfl
  have hBridge6 : q11EdgeS002G038082F00AtanH0 = N3.frac (8932193861609305183301035463219824466391296920704010964204425683687902254597582560940418175752544458455474177669953337316053) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_fcf938da9a0eb00a
  have hBridge7 : q11EdgeS002G038082F00AtanP6 = N3.frac (58000124772658894382617825822664939898356093344261735954855808367458861145399410847157810261939981864085497205633196543923697652321) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_95a92e556b9d609d
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (78877368023 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 78877368023 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS002G038082F00AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (78877368023 : Int) * (8932193861609305183301035463219824466391296920704010964204425683687902254597582560940418175752544458455474177669953337316053 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (704547942474938695984557248229364374985005921938636921075779564057604054008744963425424189424351744228261670871046198016715371546773219 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G038082F00AtanDown * q11EdgeS002G038082F00AtanH0) = N3.frac (704547942474938695984557248229364374985005921938636921075779564057604054008744963425424189424351744228261670871046198016715371546773219) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (78877368023 : Int) * (58000124772658894382617825822664939898356093344261735954855808367458861145399410847157810261939981864085497205633196543923697652321 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (4574897187072934820462033621574455198981809787419873782148012910499215407878124642718644803589845979431417329425667752540961184153104617131383 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS002G038082F00AtanDown * q11EdgeS002G038082F00AtanP6) = N3.frac (4574897187072934820462033621574455198981809787419873782148012910499215407878124642718644803589845979431417329425667752540961184153104617131383) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (4574897187072934820462033621574455198981809787419873782148012910499215407878124642718644803589845979431417329425667752540961184153104617131383 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (4574897187072934820462033621574455198981809787419873782148012910499215407878124642718644803589845979431417329425667752540961184153104617131383 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS002G038082F00AtanDown * q11EdgeS002G038082F00AtanP6) / (13 : Rat)) = N3.frac (4574897187072934820462033621574455198981809787419873782148012910499215407878124642718644803589845979431417329425667752540961184153104617131383) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((704547942474938695984557248229364374985005921938636921075779564057604054008744963425424189424351744228261670871046198016715371546773219 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (4574897187072934820462033621574455198981809787419873782148012910499215407878124642718644803589845979431417329425667752540961184153104617131383 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (11072700584586090463730221412070267257006461943886293623970001415610199997473808923455345268563911526740218091045112680574555706737694533386562764789669638864977 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS002G038082F00AtanDown * q11EdgeS002G038082F00AtanH0) - ((q11EdgeS002G038082F00AtanDown * q11EdgeS002G038082F00AtanP6) / (13 : Rat))) = N3.frac (11072700584586090463730221412070267257006461943886293623970001415610199997473808923455345268563911526740218091045112680574555706737694533386562764789669638864977) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((704547942474938695984557248229364374985005921938636921075779564057604054008744963425424189424351744228261670871046198016715371546773219 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (4574897187072934820462033621574455198981809787419873782148012910499215407878124642718644803589845979431417329425667752540961184153104617131383 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (11072700584586122167767727827508573058899459454860822567911828235335510283203278683018121863967685566948706968677750140296648626615219642247568945804666359349167 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS002G038082F00AtanDown * q11EdgeS002G038082F00AtanH0) + ((q11EdgeS002G038082F00AtanDown * q11EdgeS002G038082F00AtanP6) / (13 : Rat))) = N3.frac (11072700584586122167767727827508573058899459454860822567911828235335510283203278683018121863967685566948706968677750140296648626615219642247568945804666359349167) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((9859671003 : Int) * 1099511627776 - (78877368023 : Int) * 137438953472) * (1099511627776 : Int) = (1 : Int) * 137438953472 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS002G038082F00AtanUp - q11EdgeS002G038082F00AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((11072700584586122167767727827508573058899459454860822567911828235335510283203278683018121863967685566948706968677750140296648626615219642247568945804666359349167 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (11072700584726741331216711697571157106115492631103268171248171860825961008449603552993258206326004755361201964518644544409012387943545096312042486616288200327087 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS002G038082F00AtanDown * q11EdgeS002G038082F00AtanH0) + ((q11EdgeS002G038082F00AtanDown * q11EdgeS002G038082F00AtanP6) / (13 : Rat))) + (q11EdgeS002G038082F00AtanUp - q11EdgeS002G038082F00AtanDown)) = N3.frac (11072700584726741331216711697571157106115492631103268171248171860825961008449603552993258206326004755361201964518644544409012387943545096312042486616288200327087) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS002G038082F00AtanSeries.lo = N3.frac (11072700584586090463730221412070267257006461943886293623970001415610199997473808923455345268563911526740218091045112680574555706737694533386562764789669638864977) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b735baba7a8375a2
  have hBridge52 : q11EdgeS002G038082F00AtanSeries.hi = N3.frac (11072700584726741331216711697571157106115492631103268171248171860825961008449603552993258206326004755361201964518644544409012387943545096312042486616288200327087) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_81cfa2652b19dc99
  have hInt53 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (11072700584586090463730221412070267257006461943886293623970001415610199997473808923455345268563911526740218091045112680574555706737694533386562764789669638864977 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (11072700584586090463730221412070267257006461943886293623970001415610199997473808923455345268563911526740218091045112680574555706737694533386562764789669638864977 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS002G038082F00AtanDown * q11EdgeS002G038082F00AtanH0) - ((q11EdgeS002G038082F00AtanDown * q11EdgeS002G038082F00AtanP6) / (13 : Rat))) = q11EdgeS002G038082F00AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (11072700584726741331216711697571157106115492631103268171248171860825961008449603552993258206326004755361201964518644544409012387943545096312042486616288200327087 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (11072700584726741331216711697571157106115492631103268171248171860825961008449603552993258206326004755361201964518644544409012387943545096312042486616288200327087 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS002G038082F00AtanDown * q11EdgeS002G038082F00AtanH0) + ((q11EdgeS002G038082F00AtanDown * q11EdgeS002G038082F00AtanP6) / (13 : Rat))) + (q11EdgeS002G038082F00AtanUp - q11EdgeS002G038082F00AtanDown)) = q11EdgeS002G038082F00AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_3e3aef7ac7484539 : q11EdgeS002G038082F00AtanShifted.lo = N3.frac (11072700584586090463730221412070267257006461943886293623970001415610199997473808923455345268563911526740218091045112680574555706737694533386562764789669638864977) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G038082F00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_a6805cc0bcfc0ef1 : q11EdgeS002G038082F00AtanShifted.hi = N3.frac (11072700584726741331216711697571157106115492631103268171248171860825961008449603552993258206326004755361201964518644544409012387943545096312042486616288200327087) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G038082F00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G038082F00AtanShifted_exact : atanS q11EdgeS002G038082F00AtanReduced = q11EdgeS002G038082F00AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G038082F00AtanReduced q11EdgeS002G038082F00AtanRatio q11EdgeS002G038082F00AtanIndex q11EdgeS002G038082F00AtanSeries q11EdgeS002G038082F00AtanShifted
    q11EdgeS002G038082F00AtanIndex_exact q11EdgeS002G038082F00AtanRatio_exact q11EdgeS002G038082F00AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G038082F00AtanSeries.lo = N3.frac (11072700584586090463730221412070267257006461943886293623970001415610199997473808923455345268563911526740218091045112680574555706737694533386562764789669638864977) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b735baba7a8375a2
  have hBridge5 : q11EdgeS002G038082F00AtanSeries.hi = N3.frac (11072700584726741331216711697571157106115492631103268171248171860825961008449603552993258206326004755361201964518644544409012387943545096312042486616288200327087) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_81cfa2652b19dc99
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (11072700584586090463730221412070267257006461943886293623970001415610199997473808923455345268563911526740218091045112680574555706737694533386562764789669638864977 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (11072700584586090463730221412070267257006461943886293623970001415610199997473808923455345268563911526740218091045112680574555706737694533386562764789669638864977 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS002G038082F00AtanSeries.lo) = N3.frac (11072700584586090463730221412070267257006461943886293623970001415610199997473808923455345268563911526740218091045112680574555706737694533386562764789669638864977) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (11072700584726741331216711697571157106115492631103268171248171860825961008449603552993258206326004755361201964518644544409012387943545096312042486616288200327087 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (11072700584726741331216711697571157106115492631103268171248171860825961008449603552993258206326004755361201964518644544409012387943545096312042486616288200327087 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS002G038082F00AtanSeries.hi) = N3.frac (11072700584726741331216711697571157106115492631103268171248171860825961008449603552993258206326004755361201964518644544409012387943545096312042486616288200327087) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS002G038082F00AtanShifted.lo = N3.frac (11072700584586090463730221412070267257006461943886293623970001415610199997473808923455345268563911526740218091045112680574555706737694533386562764789669638864977) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3e3aef7ac7484539
  have hBridge17 : q11EdgeS002G038082F00AtanShifted.hi = N3.frac (11072700584726741331216711697571157106115492631103268171248171860825961008449603552993258206326004755361201964518644544409012387943545096312042486616288200327087) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a6805cc0bcfc0ef1
  have hInt18 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (11072700584586090463730221412070267257006461943886293623970001415610199997473808923455345268563911526740218091045112680574555706737694533386562764789669638864977 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (11072700584586090463730221412070267257006461943886293623970001415610199997473808923455345268563911526740218091045112680574555706737694533386562764789669638864977 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS002G038082F00AtanSeries.lo) = q11EdgeS002G038082F00AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (11072700584726741331216711697571157106115492631103268171248171860825961008449603552993258206326004755361201964518644544409012387943545096312042486616288200327087 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (11072700584726741331216711697571157106115492631103268171248171860825961008449603552993258206326004755361201964518644544409012387943545096312042486616288200327087 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS002G038082F00AtanSeries.hi) = q11EdgeS002G038082F00AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS002G038082F00AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_901c6f7716496a26 : q11EdgeS002G038082F00AtanPositive.lo = N3.frac (4421079592473892192024548412737936466553056274259787941978248988130659123272212479550627855221320458209299744233257360817603925902471453102568625668453087546823528898821780557) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G038082F00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_1cd81c4fdaef363f : q11EdgeS002G038082F00AtanPositive.hi = N3.frac (4421079592476574894437335894274846488061033378274251899592345147645146370575054212450016071611977153971755410222322910952393153618391399793150617278030965583579157346562968499) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G038082F00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G038082F00AtanPositive_exact : atanP q11EdgeS002G038082F00AtanMagnitude = q11EdgeS002G038082F00AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G038082F00AtanMagnitude q11EdgeS002G038082F00AtanReduced q11EdgeS002G038082F00AtanShifted q11EdgeS002G038082F00AtanPositive
    q11EdgeS002G038082F00AtanReduced_exact q11EdgeS002G038082F00AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G038082F00AtanMagnitude = N3.frac (3636631973751782388309) (260886698525000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (260886698525000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 260886698524999999999 rfl
  have hInt7 : (1 : Int) * 260886698525000000000 < (3636631973751782388309 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3375745275226782388308 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G038082F00AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G038082F00AtanShifted.lo = N3.frac (11072700584586090463730221412070267257006461943886293623970001415610199997473808923455345268563911526740218091045112680574555706737694533386562764789669638864977) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3e3aef7ac7484539
  have hBridge24 : q11EdgeS002G038082F00AtanShifted.hi = N3.frac (11072700584726741331216711697571157106115492631103268171248171860825961008449603552993258206326004755361201964518644544409012387943545096312042486616288200327087) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a6805cc0bcfc0ef1
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (11072700584726741331216711697571157106115492631103268171248171860825961008449603552993258206326004755361201964518644544409012387943545096312042486616288200327087 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4421079592473892192024548412737936466553056274259787941978248988130659123272212479550627855221320458209299744233257360817603925902471453102568625668453087546823528898821780557 : Int) * 100000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G038082F00AtanShifted.hi) = N3.frac (4421079592473892192024548412737936466553056274259787941978248988130659123272212479550627855221320458209299744233257360817603925902471453102568625668453087546823528898821780557) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (11072700584586090463730221412070267257006461943886293623970001415610199997473808923455345268563911526740218091045112680574555706737694533386562764789669638864977 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4421079592476574894437335894274846488061033378274251899592345147645146370575054212450016071611977153971755410222322910952393153618391399793150617278030965583579157346562968499 : Int) * 200000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G038082F00AtanShifted.lo) = N3.frac (4421079592476574894437335894274846488061033378274251899592345147645146370575054212450016071611977153971755410222322910952393153618391399793150617278030965583579157346562968499) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G038082F00AtanPositive.lo = N3.frac (4421079592473892192024548412737936466553056274259787941978248988130659123272212479550627855221320458209299744233257360817603925902471453102568625668453087546823528898821780557) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_901c6f7716496a26
  have hBridge46 : q11EdgeS002G038082F00AtanPositive.hi = N3.frac (4421079592476574894437335894274846488061033378274251899592345147645146370575054212450016071611977153971755410222322910952393153618391399793150617278030965583579157346562968499) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1cd81c4fdaef363f
  have hInt47 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (4421079592473892192024548412737936466553056274259787941978248988130659123272212479550627855221320458209299744233257360817603925902471453102568625668453087546823528898821780557 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4421079592473892192024548412737936466553056274259787941978248988130659123272212479550627855221320458209299744233257360817603925902471453102568625668453087546823528898821780557 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G038082F00AtanShifted.hi) = q11EdgeS002G038082F00AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (4421079592476574894437335894274846488061033378274251899592345147645146370575054212450016071611977153971755410222322910952393153618391399793150617278030965583579157346562968499 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4421079592476574894437335894274846488061033378274251899592345147645146370575054212450016071611977153971755410222322910952393153618391399793150617278030965583579157346562968499 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G038082F00AtanShifted.lo) = q11EdgeS002G038082F00AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G038082F00AtanValue_exact : atanI q11EdgeS002G038082F00AtanArgument = q11EdgeS002G038082F00AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G038082F00AtanArgument q11EdgeS002G038082F00AtanMagnitude q11EdgeS002G038082F00AtanPositive q11EdgeS002G038082F00AtanValue
    q11EdgeS002G038082F00AtanMagnitude_exact q11EdgeS002G038082F00AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G038082F00AtanArgument = N3.frac (3636631973751782388309) (260886698525000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (260886698525000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 260886698524999999999 rfl
  have hInt7 : (0 : Int) * 260886698525000000000 ≤ (3636631973751782388309 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3636631973751782388309 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G038082F00AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G038082F00AtanPositive.lo = N3.frac (4421079592473892192024548412737936466553056274259787941978248988130659123272212479550627855221320458209299744233257360817603925902471453102568625668453087546823528898821780557) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_901c6f7716496a26
  have hBridge10 : q11EdgeS002G038082F00AtanPositive.hi = N3.frac (4421079592476574894437335894274846488061033378274251899592345147645146370575054212450016071611977153971755410222322910952393153618391399793150617278030965583579157346562968499) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1cd81c4fdaef363f
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1648366353864 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) ≤ (4421079592473892192024548412737936466553056274259787941978248988130659123272212479550627855221320458209299744233257360817603925902471453102568625668453087546823528898821780557 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1841263519350808583019100073055424002658286232849189692573679202332419731575549928471030943454978042622543567099026144903051106195743383957876625994341300160112748749737951232 rfl
  have hInt13 : (4421079592473892192024548412737936466553056274259787941978248988130659123272212479550627855221320458209299744233257360817603925902471453102568625668453087546823528898821780557 : Int) * 1099511627776 < ((1648366353864 : Int)+1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1107734079302825627675782524816560073573686586431007376271817991185387205605421378023307082721429012554690246631492723069152720226444766643867044510927538239887251250262048767 rfl
  have hBridge14 : (rdn q11EdgeS002G038082F00AtanPositive.lo) = N3.frac (1648366353864) 1099511627776 := root129_rdn_cert (1648366353864 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1648366353866 : Int)-1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) < (4421079592476574894437335894274846488061033378274251899592345147645146370575054212450016071611977153971755410222322910952393153618391399793150617278030965583579157346562968499 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1841928417419740874527701448666515730308043697926930214492205144755592165105528460220959992649801726116933799235547249531922374842505036795079907922252654265878453218101428223 rfl
  have hInt17 : (4421079592476574894437335894274846488061033378274251899592345147645146370575054212450016071611977153971755410222322910952393153618391399793150617278030965583579157346562968499 : Int) * 1099511627776 ≤ (1648366353866 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1107069181233893336167181149205468345923929121353266854353292048762214772075442846273378033526605329060300014494971618440281451579683113806663762583016184134121546781898571776 rfl
  have hBridge18 : (rup q11EdgeS002G038082F00AtanPositive.hi) = N3.frac (1648366353866) 1099511627776 := root129_rup_cert (1648366353866 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G038082F00AtanValue.lo = N3.frac (206045794233) (137438953472) := rfl
  have hBridge20 : q11EdgeS002G038082F00AtanValue.hi = N3.frac (824183176933) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1648366353864 : Int) * 137438953472 = (206045794233 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G038082F00AtanPositive.lo) = q11EdgeS002G038082F00AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1648366353866 : Int) * 549755813888 = (824183176933 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G038082F00AtanPositive.hi) = q11EdgeS002G038082F00AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G038082F00 : EV := ⟨⟨((269275484723 : Rat) / 549755813888), ((269275484725 : Rat) / 549755813888)⟩, ⟨((72994442433 : Rat) / 68719476736), ((1167911078929 : Rat) / 1099511627776)⟩, ⟨((206045794233 : Rat) / 137438953472), ((824183176933 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS002G038082F00AtU_exact : edge q11EdgeS002G038082F00U q11EdgeS002G038082Y = q11EdgeS002G038082F00 := by
  refine q11Edge082_exact q11EdgeS002G038082F00U q11EdgeS002G038082Y q11EdgeS002G038082F00LogArgument q11EdgeS002G038082F00AtanArgument q11EdgeS002G038082F00LogValue q11EdgeS002G038082F00AtanValue q11EdgeS002G038082F00
    q11EdgeS002G038082F00LogArgument_exact q11EdgeS002G038082F00AtanArgument_exact q11EdgeS002G038082F00LogValue_exact q11EdgeS002G038082F00AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G038082F00U = N3.frac (3636631973751782388309) (1260383001005667205000) := rfl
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
  have hInt18 : (0 : Int) * 1260383001005667205000 ≤ (3636631973751782388309 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3636631973751782388309 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G038082F00U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (252076600201133441 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 252076600201133440 rfl
  have hInt22 : (0 : Int) * 252076600201133441 ≤ (52177339705000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 52177339705000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G038082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G038082F00LogValue.lo = N3.frac (72994442433) (34359738368) := rfl
  have hBridge25 : q11EdgeS002G038082F00LogValue.hi = N3.frac (1167911078929) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (72994442433 : Int) * (68719476736 : Int) = (72994442433 : Int) * 2 * 34359738368 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G038082F00LogValue.lo) = N3.frac (72994442433) (68719476736) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1167911078929 : Int) * (1099511627776 : Int) = (1167911078929 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G038082F00LogValue.hi) = N3.frac (1167911078929) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G038082F00AtanValue.lo = N3.frac (206045794233) (137438953472) := rfl
  have hBridge37 : q11EdgeS002G038082F00AtanValue.hi = N3.frac (824183176933) (549755813888) := rfl
  have hInt38 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((72994442433 : Int) * 1 - (1 : Int) * 68719476736) * (68719476736 : Int) = (4274965697 : Int) * 68719476736 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G038082F00LogValue.lo) - (1 : Rat)) = N3.frac (4274965697) (68719476736) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1260383001005667205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (86612860316058812098155642880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3636631973751782388309 : Int) * (4274965697 : Int) * (86612860316058812098155642880000 : Int) = (15546476940402274102629708836373 : Int) * 1260383001005667205000 * 68719476736 := rfl
  have hBridge47 : (q11EdgeS002G038082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G038082F00LogValue.lo) - (1 : Rat))) = N3.frac (15546476940402274102629708836373) (86612860316058812098155642880000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (252076600201133441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (541330376975367575613472768 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (52177339705000000 : Int) * (206045794233 : Int) * (541330376975367575613472768 : Int) = (167983146882527670644765625 : Int) * 252076600201133441 * 137438953472 := rfl
  have hBridge52 : (q11EdgeS002G038082Y * q11EdgeS002G038082F00AtanValue.lo) = N3.frac (167983146882527670644765625) (541330376975367575613472768) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (86612860316058812098155642880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (541330376975367575613472768 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (86612860316058812098155642880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((15546476940402274102629708836373 : Int) * 541330376975367575613472768 + (167983146882527670644765625 : Int) * 86612860316058812098155642880000) * (86612860316058812098155642880000 : Int) = (42423780441606701405792208836373 : Int) * 86612860316058812098155642880000 * 541330376975367575613472768 := rfl
  have hBridge57 : ((q11EdgeS002G038082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G038082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS002G038082Y * q11EdgeS002G038082F00AtanValue.lo)) = N3.frac (42423780441606701405792208836373) (86612860316058812098155642880000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1167911078929 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (68399451153 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G038082F00LogValue.hi) - (1 : Rat)) = N3.frac (68399451153) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (1260383001005667205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (1385805765056940993570490286080000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (3636631973751782388309 : Int) * (68399451153 : Int) * (1385805765056940993570490286080000 : Int) = (248743631050073017615827123770277 : Int) * 1260383001005667205000 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS002G038082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G038082F00LogValue.hi) - (1 : Rat))) = N3.frac (248743631050073017615827123770277) (1385805765056940993570490286080000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (252076600201133441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (2165321507901470302453891072 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (52177339705000000 : Int) * (824183176933 : Int) * (2165321507901470302453891072 : Int) = (671932587530925953511953125 : Int) * 252076600201133441 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS002G038082Y * q11EdgeS002G038082F00AtanValue.hi) = N3.frac (671932587530925953511953125) (2165321507901470302453891072) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (1385805765056940993570490286080000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (2165321507901470302453891072 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1385805765056940993570490286080000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((248743631050073017615827123770277 : Int) * 2165321507901470302453891072 + (671932587530925953511953125 : Int) * 1385805765056940993570490286080000) * (1385805765056940993570490286080000 : Int) = (678780487069865627863477123770277 : Int) * 1385805765056940993570490286080000 * 2165321507901470302453891072 := rfl
  have hBridge77 : ((q11EdgeS002G038082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G038082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS002G038082Y * q11EdgeS002G038082F00AtanValue.hi)) = N3.frac (678780487069865627863477123770277) (1385805765056940993570490286080000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (86612860316058812098155642880000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (538550969446 : Int) * 86612860316058812098155642880000 ≤ (42423780441606701405792208836373 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 58161162059704270879640621416448 rfl
  have hInt80 : (42423780441606701405792208836373 : Int) * 1099511627776 < ((538550969446 : Int)+1) * 86612860316058812098155642880000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 28451698256354541218515021463551 rfl
  have hBridge81 : (rdn ((q11EdgeS002G038082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G038082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS002G038082Y * q11EdgeS002G038082F00AtanValue.lo))) = N3.frac (538550969446) 1099511627776 := root129_rdn_cert (538550969446 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (1385805765056940993570490286080000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((538550969450 : Int)-1) * 1385805765056940993570490286080000 < (678780487069865627863477123770277 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1345376355987173969374536586493951 rfl
  have hInt84 : (678780487069865627863477123770277 : Int) * 1099511627776 ≤ (538550969450 : Int) * 1385805765056940993570490286080000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 40429409069767024195953699586048 rfl
  have hBridge85 : (rup ((q11EdgeS002G038082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G038082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS002G038082Y * q11EdgeS002G038082F00AtanValue.hi))) = N3.frac (538550969450) 1099511627776 := root129_rup_cert (538550969450 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G038082F00.g.lo = N3.frac (269275484723) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (538550969446 : Int) * 549755813888 = (269275484723 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G038082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G038082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS002G038082Y * q11EdgeS002G038082F00AtanValue.lo))) = q11EdgeS002G038082F00.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G038082F00.g.hi = N3.frac (269275484725) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (538550969450 : Int) * 549755813888 = (269275484725 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G038082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G038082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS002G038082Y * q11EdgeS002G038082F00AtanValue.hi))) = q11EdgeS002G038082F00.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G038082F00.l.lo = N3.frac (72994442433) (68719476736) := rfl
  have hInt97 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (72994442433 : Int) * 68719476736 = (72994442433 : Int) * 68719476736 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G038082F00LogValue.lo) = q11EdgeS002G038082F00.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G038082F00.l.hi = N3.frac (1167911078929) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1167911078929 : Int) * 1099511627776 = (1167911078929 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G038082F00LogValue.hi) = q11EdgeS002G038082F00.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G038082F00.a.lo = N3.frac (206045794233) (137438953472) := rfl
  have hInt107 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (206045794233 : Int) * 137438953472 = (206045794233 : Int) * 137438953472 := rfl
  have hBridge110 : q11EdgeS002G038082F00AtanValue.lo = q11EdgeS002G038082F00.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G038082F00.a.hi = N3.frac (824183176933) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (824183176933 : Int) * 549755813888 = (824183176933 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS002G038082F00AtanValue.hi = q11EdgeS002G038082F00.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G038082F00_exact : edge (q11EdgeS002G038082X + frequencyEdge 0) q11EdgeS002G038082Y = q11EdgeS002G038082F00 := by
  rw [q11EdgeS002G038082F00U_exact]
  exact q11EdgeS002G038082F00AtU_exact

end Li2Lean.P0.Q11Data
end
