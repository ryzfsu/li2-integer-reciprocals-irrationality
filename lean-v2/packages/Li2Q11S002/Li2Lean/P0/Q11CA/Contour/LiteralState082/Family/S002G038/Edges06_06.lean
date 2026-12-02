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
def q11EdgeS002G038082P06U : Rat := ((1746057472243281580809 : Rat) / 1260383001005667205000)
def q11EdgeS002G038082P06LogArgument : Rat := ((3116778565843872265177863437256925997094481 : Rat) / 1588565309224051698690396527212512025000000)
def q11EdgeS002G038082P06AtanArgument : Rat := ((1746057472243281580809 : Rat) / 260886698525000000000)
theorem q11EdgeS002G038082P06U_exact : q11EdgeS002G038082X - pinnedEdge 6 = q11EdgeS002G038082P06U := by
  have hBridge1 : q11EdgeS002G038082X = N3.frac (3006440473248948785809) (1260383001005667205000) := rfl
  have hBridge2 : pinnedEdge 6 = N3.frac (32) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1260383001005667205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1260383001005667205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((3006440473248948785809 : Int) * 32 - (32 : Int) * 1260383001005667205000) * (1260383001005667205000 : Int) = (1746057472243281580809 : Int) * 1260383001005667205000 * 32 := rfl
  have hBridge7 : (q11EdgeS002G038082X - pinnedEdge 6) = N3.frac (1746057472243281580809) (1260383001005667205000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS002G038082P06U = N3.frac (1746057472243281580809) (1260383001005667205000) := rfl
  have hInt9 : (1260383001005667205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1260383001005667205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1746057472243281580809 : Int) * 1260383001005667205000 = (1746057472243281580809 : Int) * 1260383001005667205000 := rfl
  have hBridge12 : (q11EdgeS002G038082X - pinnedEdge 6) = q11EdgeS002G038082P06U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS002G038082P06LogArgument_exact : q11EdgeS002G038082P06U ^ 2 + q11EdgeS002G038082Y ^ 2 = q11EdgeS002G038082P06LogArgument := by
  have hBridge1 : q11EdgeS002G038082P06U = N3.frac (1746057472243281580809) (1260383001005667205000) := rfl
  have hInt2 : (1260383001005667205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1260383001005667205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1588565309224051698690396527212512025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1746057472243281580809 : Int) * (1746057472243281580809 : Int) * (1588565309224051698690396527212512025000000 : Int) = (3048716696376598028002238437256925997094481 : Int) * 1260383001005667205000 * 1260383001005667205000 := rfl
  have hBridge6 : (q11EdgeS002G038082P06U * q11EdgeS002G038082P06U) = N3.frac (3048716696376598028002238437256925997094481) (1588565309224051698690396527212512025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G038082P06U ^ 2) = (q11EdgeS002G038082P06U * q11EdgeS002G038082P06U) := pow_two q11EdgeS002G038082P06U
  have hBridge8 : (q11EdgeS002G038082P06U ^ 2) = N3.frac (3048716696376598028002238437256925997094481) (1588565309224051698690396527212512025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((3048716696376598028002238437256925997094481 : Int) * 63542612368962067947615861088500481 + (2722474778690969487025000000000000 : Int) * 1588565309224051698690396527212512025000000) * (1588565309224051698690396527212512025000000 : Int) = (3116778565843872265177863437256925997094481 : Int) * 1588565309224051698690396527212512025000000 * 63542612368962067947615861088500481 := rfl
  have hBridge21 : ((q11EdgeS002G038082P06U ^ 2) + (q11EdgeS002G038082Y ^ 2)) = N3.frac (3116778565843872265177863437256925997094481) (1588565309224051698690396527212512025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G038082P06LogArgument = N3.frac (3116778565843872265177863437256925997094481) (1588565309224051698690396527212512025000000) := rfl
  have hInt23 : (1588565309224051698690396527212512025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1588565309224051698690396527212512025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3116778565843872265177863437256925997094481 : Int) * 1588565309224051698690396527212512025000000 = (3116778565843872265177863437256925997094481 : Int) * 1588565309224051698690396527212512025000000 := rfl
  have hBridge26 : ((q11EdgeS002G038082P06U ^ 2) + (q11EdgeS002G038082Y ^ 2)) = q11EdgeS002G038082P06LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G038082P06AtanArgument_exact : q11EdgeS002G038082P06U / q11EdgeS002G038082Y = q11EdgeS002G038082P06AtanArgument := by
  have hBridge1 : q11EdgeS002G038082P06U = N3.frac (1746057472243281580809) (1260383001005667205000) := rfl
  have hBridge2 : q11EdgeS002G038082Y = N3.frac (52177339705000000) (252076600201133441) := rfl
  have hInt3 : (1260383001005667205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (252076600201133441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (260886698525000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (52177339705000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1746057472243281580809 : Int) * 252076600201133441 * (260886698525000000000 : Int) = (1746057472243281580809 : Int) * 1260383001005667205000 * (52177339705000000 : Int) := rfl
  have hBridge8 : (q11EdgeS002G038082P06U / q11EdgeS002G038082Y) = N3.frac (1746057472243281580809) (260886698525000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G038082P06AtanArgument = N3.frac (1746057472243281580809) (260886698525000000000) := rfl
  have hInt10 : (260886698525000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (260886698525000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1746057472243281580809 : Int) * 260886698525000000000 = (1746057472243281580809 : Int) * 260886698525000000000 := rfl
  have hBridge13 : (q11EdgeS002G038082P06U / q11EdgeS002G038082Y) = q11EdgeS002G038082P06AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G038082P06LogK : Int := 1
def q11EdgeS002G038082P06LogDown : Rat := ((1078625554281 : Rat) / 1099511627776)
def q11EdgeS002G038082P06LogUp : Rat := ((539312777141 : Rat) / 549755813888)
def q11EdgeS002G038082P06LogY : Rat := ((-20886073495 : Rat) / 2178137182057)
theorem q11EdgeS002G038082P06LogK_exact : logRed q11EdgeS002G038082P06LogArgument = q11EdgeS002G038082P06LogK := by
  have hBridge1 : q11EdgeS002G038082P06LogArgument = N3.frac (3116778565843872265177863437256925997094481) (1588565309224051698690396527212512025000000) := rfl
  have hInt2 : (1588565309224051698690396527212512025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (319981312330044182839745161333571424343921 : Int) * 3116778565843872265177863437256925997094481 + (-627806039795757783203654312545150664523747 : Int) * 1588565309224051698690396527212512025000000 = 1 := rfl
  have hBridge4 : q11EdgeS002G038082P06LogArgument.num = (3116778565843872265177863437256925997094481 : Int) ∧ q11EdgeS002G038082P06LogArgument.den = (1588565309224051698690396527212512025000000 : Nat) := N3.canonical hInt2 (319981312330044182839745161333571424343921) (-627806039795757783203654312545150664523747) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 141 ≤ 3116778565843872265177863437256925997094481 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (3116778565843872265177863437256925997094481 : Nat) < 2 ^ (141 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 3116778565843872265177863437256925997094481 = 141 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 140 ≤ 1588565309224051698690396527212512025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (1588565309224051698690396527212512025000000 : Nat) < 2 ^ (140 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 1588565309224051698690396527212512025000000 = 140 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (1588565309224051698690396527212512025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (3177130618448103397380793054425024050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3116778565843872265177863437256925997094481 : Int) * 1 * (3177130618448103397380793054425024050000000 : Int) = (3116778565843872265177863437256925997094481 : Int) * 1588565309224051698690396527212512025000000 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS002G038082P06LogArgument / pow2z (1 : Int)) = N3.frac (3116778565843872265177863437256925997094481) (3177130618448103397380793054425024050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (3177130618448103397380793054425024050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3177130618448103397380793054425024049999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (3116778565843872265177863437256925997094481 : Int) * 3 ≤ (4 : Int) * 3177130618448103397380793054425024050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3358186776260796793989581905929318208716557 rfl
  have hBridge42 : (q11EdgeS002G038082P06LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (3177130618448103397380793054425024050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3177130618448103397380793054425024049999999 rfl
  have hInt45 : (2 : Int) * 3177130618448103397380793054425024050000000 ≤ (3116778565843872265177863437256925997094481 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2996074460635410000772004202920729891283443 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS002G038082P06LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (141 : Int) - 140 = 1 := rfl
  have he : (Nat.log2 q11EdgeS002G038082P06LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G038082P06LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 3116778565843872265177863437256925997094481 : Int) - (Nat.log2 1588565309224051698690396527212512025000000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS002G038082P06LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS002G038082P06LogDown_exact : rdn (q11EdgeS002G038082P06LogArgument / pow2z q11EdgeS002G038082P06LogK) = q11EdgeS002G038082P06LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G038082P06LogK = pow2z (1 : Int) := by simp only [q11EdgeS002G038082P06LogK]
  have hBridge8 : pow2z q11EdgeS002G038082P06LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G038082P06LogArgument = N3.frac (3116778565843872265177863437256925997094481) (1588565309224051698690396527212512025000000) := rfl
  have hInt10 : (1588565309224051698690396527212512025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3177130618448103397380793054425024050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3116778565843872265177863437256925997094481 : Int) * 1 * (3177130618448103397380793054425024050000000 : Int) = (3116778565843872265177863437256925997094481 : Int) * 1588565309224051698690396527212512025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS002G038082P06LogArgument / pow2z q11EdgeS002G038082P06LogK) = N3.frac (3116778565843872265177863437256925997094481) (3177130618448103397380793054425024050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (3177130618448103397380793054425024050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1078625554281 : Int) * 3177130618448103397380793054425024050000000 ≤ (3116778565843872265177863437256925997094481 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1620938327675838107650581707319192725904256 rfl
  have hInt18 : (3116778565843872265177863437256925997094481 : Int) * 1099511627776 < ((1078625554281 : Int)+1) * 3177130618448103397380793054425024050000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1556192290772265289730211347105831324095743 rfl
  have hBridge19 : (rdn (q11EdgeS002G038082P06LogArgument / pow2z q11EdgeS002G038082P06LogK)) = N3.frac (1078625554281) 1099511627776 := root129_rdn_cert (1078625554281 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G038082P06LogDown = N3.frac (1078625554281) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1078625554281 : Int) * 1099511627776 = (1078625554281 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS002G038082P06LogArgument / pow2z q11EdgeS002G038082P06LogK)) = q11EdgeS002G038082P06LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G038082P06LogUp_exact : rup (q11EdgeS002G038082P06LogArgument / pow2z q11EdgeS002G038082P06LogK) = q11EdgeS002G038082P06LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G038082P06LogK = pow2z (1 : Int) := by simp only [q11EdgeS002G038082P06LogK]
  have hBridge8 : pow2z q11EdgeS002G038082P06LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G038082P06LogArgument = N3.frac (3116778565843872265177863437256925997094481) (1588565309224051698690396527212512025000000) := rfl
  have hInt10 : (1588565309224051698690396527212512025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3177130618448103397380793054425024050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3116778565843872265177863437256925997094481 : Int) * 1 * (3177130618448103397380793054425024050000000 : Int) = (3116778565843872265177863437256925997094481 : Int) * 1588565309224051698690396527212512025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS002G038082P06LogArgument / pow2z q11EdgeS002G038082P06LogK) = N3.frac (3116778565843872265177863437256925997094481) (3177130618448103397380793054425024050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (3177130618448103397380793054425024050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1078625554282 : Int)-1) * 3177130618448103397380793054425024050000000 < (3116778565843872265177863437256925997094481 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1620938327675838107650581707319192725904255 rfl
  have hInt18 : (3116778565843872265177863437256925997094481 : Int) * 1099511627776 ≤ (1078625554282 : Int) * 3177130618448103397380793054425024050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1556192290772265289730211347105831324095744 rfl
  have hBridge19 : (rup (q11EdgeS002G038082P06LogArgument / pow2z q11EdgeS002G038082P06LogK)) = N3.frac (1078625554282) 1099511627776 := root129_rup_cert (1078625554282 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G038082P06LogUp = N3.frac (539312777141) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1078625554282 : Int) * 549755813888 = (539312777141 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS002G038082P06LogArgument / pow2z q11EdgeS002G038082P06LogK)) = q11EdgeS002G038082P06LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G038082P06LogY_exact : logCoordinate q11EdgeS002G038082P06LogDown = q11EdgeS002G038082P06LogY := by
  have hBridge1 : q11EdgeS002G038082P06LogDown = N3.frac (1078625554281) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1078625554281 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-20886073495 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS002G038082P06LogDown - (1 : Rat)) = N3.frac (-20886073495) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1078625554281 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2178137182057 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS002G038082P06LogDown + (1 : Rat)) = N3.frac (2178137182057) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2178137182057 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2178137182057 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-20886073495 : Int) * 1099511627776 * (2178137182057 : Int) = (-20886073495 : Int) * 1099511627776 * (2178137182057 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G038082P06LogDown - (1 : Rat)) / (q11EdgeS002G038082P06LogDown + (1 : Rat))) = N3.frac (-20886073495) (2178137182057) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G038082P06LogDown = ((q11EdgeS002G038082P06LogDown - (1 : Rat)) / (q11EdgeS002G038082P06LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G038082P06LogDown = N3.frac (-20886073495) (2178137182057) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G038082P06LogY = N3.frac (-20886073495) (2178137182057) := rfl
  have hInt23 : (2178137182057 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2178137182057 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-20886073495 : Int) * 2178137182057 = (-20886073495 : Int) * 2178137182057 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G038082P06LogDown = q11EdgeS002G038082P06LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G038082P06LogH0 : Rat := ((237958264815966733224607461854857329432733364097456269211387531319421823111849588394174008551586486020093369592488178999861476 : Rat) / 237950971360524861506717164040593105863066274653258411895624072133341935712165804745169409988178593919632827942573771952493651)
def q11EdgeS002G038082P06LogH1 : Rat := ((16719363126047300920722581950806539671327887780257067216933479987011021501855240360770853281486166913 : Rat) / 50155322181986719819311804151466615350887365328692198709736226608174489864193651451275917502909880099)
def q11EdgeS002G038082P06LogH2 : Rat := ((10572436647311211059666885168806037041187378791299362514722648262595505615776 : Rat) / 52858711372258135863217740345108096933750776846399270699562272197939662168255)
def q11EdgeS002G038082P06LogH3 : Rat := ((2228471937272264247249900395412806522845860870478799 : Rat) / 15598187968633330257963732429458826201098932784580693)
def q11EdgeS002G038082P06LogH4 : Rat := ((52191023475045643263898964 : Rat) / 469683876802061667512373651)
def q11EdgeS002G038082P06LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G038082P06LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G038082P06LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G038082P06LogP1 : Rat := ((436228066038541515025 : Rat) / 4744281583859208762751249)
def q11EdgeS002G038082P06LogP2 : Rat := ((190294925599726137121616831680422300750625 : Rat) / 22508207746945642507884173779882866091051851060001)
def q11EdgeS002G038082P06LogP3 : Rat := ((83011987371316677660396819326756155690219384143975282215640625 : Rat) / 106785275499511385582258061303248680674243993629089435756691458985736691249)
def q11EdgeS002G038082P06LogP4 : Rat := ((36212158709005305927867021273543525709883679819883232552264374897523978438437890625 : Rat) / 506619415979663836558705092439056720716033993219113118280163905133075655193875267184605227302120001)
def q11EdgeS002G038082P06LogP5 : Rat := ((15796759960710112847622578796562357553860107163929846518882851083404499805710614338746111249052744140625 : Rat) / 2403545165257826883906233980208011170334002774275337493895192647811534704163290957021913232203824181006392201440139110631249)
def q11EdgeS002G038082P06LogP6 : Rat := ((6890990047335639575532177470343095840337839904685383473615810926333016997188389106077490198533886594823363636563379150390625 : Rat) / 11403095063506546599576548720775824115398417472207527677288264836682713401556175036029452578965167007403706526575334929168541812280126558526353180001)
theorem q11EdgeS002G038082P06LogH6_exact : hsum (q11EdgeS002G038082P06LogY ^ 2) 6 0 = q11EdgeS002G038082P06LogH6 := by
  have hBridge1 : q11EdgeS002G038082P06LogY = N3.frac (-20886073495) (2178137182057) := rfl
  have hInt2 : (2178137182057 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2178137182057 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4744281583859208762751249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-20886073495 : Int) * (-20886073495 : Int) * (4744281583859208762751249 : Int) = (436228066038541515025 : Int) * 2178137182057 * 2178137182057 := rfl
  have hBridge6 : (q11EdgeS002G038082P06LogY * q11EdgeS002G038082P06LogY) = N3.frac (436228066038541515025) (4744281583859208762751249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G038082P06LogY ^ 2) = (q11EdgeS002G038082P06LogY * q11EdgeS002G038082P06LogY) := pow_two q11EdgeS002G038082P06LogY
  have hBridge8 : (q11EdgeS002G038082P06LogY ^ 2) = N3.frac (436228066038541515025) (4744281583859208762751249) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G038082P06LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G038082P06LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G038082P06LogH5_exact : hsum (q11EdgeS002G038082P06LogY ^ 2) 5 1 = q11EdgeS002G038082P06LogH5 := by
  have hBridge1 : q11EdgeS002G038082P06LogY = N3.frac (-20886073495) (2178137182057) := rfl
  have hInt2 : (2178137182057 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2178137182057 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4744281583859208762751249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-20886073495 : Int) * (-20886073495 : Int) * (4744281583859208762751249 : Int) = (436228066038541515025 : Int) * 2178137182057 * 2178137182057 := rfl
  have hBridge6 : (q11EdgeS002G038082P06LogY * q11EdgeS002G038082P06LogY) = N3.frac (436228066038541515025) (4744281583859208762751249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G038082P06LogY ^ 2) = (q11EdgeS002G038082P06LogY * q11EdgeS002G038082P06LogY) := pow_two q11EdgeS002G038082P06LogY
  have hBridge8 : (q11EdgeS002G038082P06LogY ^ 2) = N3.frac (436228066038541515025) (4744281583859208762751249) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G038082P06LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G038082P06LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (4744281583859208762751249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (436228066038541515025 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4744281583859208762751249 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G038082P06LogY ^ 2) * q11EdgeS002G038082P06LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G038082P06LogY ^ 2) * q11EdgeS002G038082P06LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G038082P06LogY ^ 2) * q11EdgeS002G038082P06LogH6)) = q11EdgeS002G038082P06LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G038082P06LogY ^ 2) 5 0 q11EdgeS002G038082P06LogH6 q11EdgeS002G038082P06LogH5 q11EdgeS002G038082P06LogH6_exact hBridge32
theorem q11EdgeS002G038082P06LogH4_exact : hsum (q11EdgeS002G038082P06LogY ^ 2) 4 2 = q11EdgeS002G038082P06LogH4 := by
  have hBridge1 : q11EdgeS002G038082P06LogY = N3.frac (-20886073495) (2178137182057) := rfl
  have hInt2 : (2178137182057 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2178137182057 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4744281583859208762751249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-20886073495 : Int) * (-20886073495 : Int) * (4744281583859208762751249 : Int) = (436228066038541515025 : Int) * 2178137182057 * 2178137182057 := rfl
  have hBridge6 : (q11EdgeS002G038082P06LogY * q11EdgeS002G038082P06LogY) = N3.frac (436228066038541515025) (4744281583859208762751249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G038082P06LogY ^ 2) = (q11EdgeS002G038082P06LogY * q11EdgeS002G038082P06LogY) := pow_two q11EdgeS002G038082P06LogY
  have hBridge8 : (q11EdgeS002G038082P06LogY ^ 2) = N3.frac (436228066038541515025) (4744281583859208762751249) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G038082P06LogH4 = N3.frac (52191023475045643263898964) (469683876802061667512373651) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G038082P06LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (4744281583859208762751249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (52187097422451296390263739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (436228066038541515025 : Int) * (1 : Int) * (52187097422451296390263739 : Int) = (436228066038541515025 : Int) * 4744281583859208762751249 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G038082P06LogY ^ 2) * q11EdgeS002G038082P06LogH5) = N3.frac (436228066038541515025) (52187097422451296390263739) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (52187097422451296390263739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (469683876802061667512373651 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 52187097422451296390263739 + (436228066038541515025 : Int) * 9) * (469683876802061667512373651 : Int) = (52191023475045643263898964 : Int) * 9 * 52187097422451296390263739 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G038082P06LogY ^ 2) * q11EdgeS002G038082P06LogH5)) = N3.frac (52191023475045643263898964) (469683876802061667512373651) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (469683876802061667512373651 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (469683876802061667512373651 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (52191023475045643263898964 : Int) * 469683876802061667512373651 = (52191023475045643263898964 : Int) * 469683876802061667512373651 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G038082P06LogY ^ 2) * q11EdgeS002G038082P06LogH5)) = q11EdgeS002G038082P06LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G038082P06LogY ^ 2) 4 1 q11EdgeS002G038082P06LogH5 q11EdgeS002G038082P06LogH4 q11EdgeS002G038082P06LogH5_exact hBridge32
theorem q11EdgeS002G038082P06LogH3_exact : hsum (q11EdgeS002G038082P06LogY ^ 2) 3 3 = q11EdgeS002G038082P06LogH3 := by
  have hBridge1 : q11EdgeS002G038082P06LogY = N3.frac (-20886073495) (2178137182057) := rfl
  have hInt2 : (2178137182057 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2178137182057 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4744281583859208762751249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-20886073495 : Int) * (-20886073495 : Int) * (4744281583859208762751249 : Int) = (436228066038541515025 : Int) * 2178137182057 * 2178137182057 := rfl
  have hBridge6 : (q11EdgeS002G038082P06LogY * q11EdgeS002G038082P06LogY) = N3.frac (436228066038541515025) (4744281583859208762751249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G038082P06LogY ^ 2) = (q11EdgeS002G038082P06LogY * q11EdgeS002G038082P06LogY) := pow_two q11EdgeS002G038082P06LogY
  have hBridge8 : (q11EdgeS002G038082P06LogY ^ 2) = N3.frac (436228066038541515025) (4744281583859208762751249) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G038082P06LogH3 = N3.frac (2228471937272264247249900395412806522845860870478799) (15598187968633330257963732429458826201098932784580693) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G038082P06LogH4 = N3.frac (52191023475045643263898964) (469683876802061667512373651) := rfl
  have hInt19 : (4744281583859208762751249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (469683876802061667512373651 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2228312566947618608280533204208403743014133254940099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (436228066038541515025 : Int) * (52191023475045643263898964 : Int) * (2228312566947618608280533204208403743014133254940099 : Int) = (22767189235091281338170172057539975961087934100 : Int) * 4744281583859208762751249 * 469683876802061667512373651 := rfl
  have hBridge23 : ((q11EdgeS002G038082P06LogY ^ 2) * q11EdgeS002G038082P06LogH4) = N3.frac (22767189235091281338170172057539975961087934100) (2228312566947618608280533204208403743014133254940099) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2228312566947618608280533204208403743014133254940099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (15598187968633330257963732429458826201098932784580693 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2228312566947618608280533204208403743014133254940099 + (22767189235091281338170172057539975961087934100 : Int) * 7) * (15598187968633330257963732429458826201098932784580693 : Int) = (2228471937272264247249900395412806522845860870478799 : Int) * 7 * 2228312566947618608280533204208403743014133254940099 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G038082P06LogY ^ 2) * q11EdgeS002G038082P06LogH4)) = N3.frac (2228471937272264247249900395412806522845860870478799) (15598187968633330257963732429458826201098932784580693) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (15598187968633330257963732429458826201098932784580693 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (15598187968633330257963732429458826201098932784580693 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2228471937272264247249900395412806522845860870478799 : Int) * 15598187968633330257963732429458826201098932784580693 = (2228471937272264247249900395412806522845860870478799 : Int) * 15598187968633330257963732429458826201098932784580693 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G038082P06LogY ^ 2) * q11EdgeS002G038082P06LogH4)) = q11EdgeS002G038082P06LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G038082P06LogY ^ 2) 3 2 q11EdgeS002G038082P06LogH4 q11EdgeS002G038082P06LogH3 q11EdgeS002G038082P06LogH4_exact hBridge32
theorem q11EdgeS002G038082P06LogH2_exact : hsum (q11EdgeS002G038082P06LogY ^ 2) 2 4 = q11EdgeS002G038082P06LogH2 := by
  have hBridge1 : q11EdgeS002G038082P06LogY = N3.frac (-20886073495) (2178137182057) := rfl
  have hInt2 : (2178137182057 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2178137182057 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4744281583859208762751249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-20886073495 : Int) * (-20886073495 : Int) * (4744281583859208762751249 : Int) = (436228066038541515025 : Int) * 2178137182057 * 2178137182057 := rfl
  have hBridge6 : (q11EdgeS002G038082P06LogY * q11EdgeS002G038082P06LogY) = N3.frac (436228066038541515025) (4744281583859208762751249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G038082P06LogY ^ 2) = (q11EdgeS002G038082P06LogY * q11EdgeS002G038082P06LogY) := pow_two q11EdgeS002G038082P06LogY
  have hBridge8 : (q11EdgeS002G038082P06LogY ^ 2) = N3.frac (436228066038541515025) (4744281583859208762751249) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G038082P06LogH2 = N3.frac (10572436647311211059666885168806037041187378791299362514722648262595505615776) (52858711372258135863217740345108096933750776846399270699562272197939662168255) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G038082P06LogH3 = N3.frac (2228471937272264247249900395412806522845860870478799) (15598187968633330257963732429458826201098932784580693) := rfl
  have hInt19 : (4744281583859208762751249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (15598187968633330257963732429458826201098932784580693 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (10571742274451627172643548069021619386750155369279854139912454439587932433651 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (436228066038541515025 : Int) * (2228471937272264247249900395412806522845860870478799 : Int) * (10571742274451627172643548069021619386750155369279854139912454439587932433651 : Int) = (138874571916777404667419956883530887444684403901674962038764601514636425 : Int) * 4744281583859208762751249 * 15598187968633330257963732429458826201098932784580693 := rfl
  have hBridge23 : ((q11EdgeS002G038082P06LogY ^ 2) * q11EdgeS002G038082P06LogH3) = N3.frac (138874571916777404667419956883530887444684403901674962038764601514636425) (10571742274451627172643548069021619386750155369279854139912454439587932433651) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (10571742274451627172643548069021619386750155369279854139912454439587932433651 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (52858711372258135863217740345108096933750776846399270699562272197939662168255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 10571742274451627172643548069021619386750155369279854139912454439587932433651 + (138874571916777404667419956883530887444684403901674962038764601514636425 : Int) * 5) * (52858711372258135863217740345108096933750776846399270699562272197939662168255 : Int) = (10572436647311211059666885168806037041187378791299362514722648262595505615776 : Int) * 5 * 10571742274451627172643548069021619386750155369279854139912454439587932433651 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G038082P06LogY ^ 2) * q11EdgeS002G038082P06LogH3)) = N3.frac (10572436647311211059666885168806037041187378791299362514722648262595505615776) (52858711372258135863217740345108096933750776846399270699562272197939662168255) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (52858711372258135863217740345108096933750776846399270699562272197939662168255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (52858711372258135863217740345108096933750776846399270699562272197939662168255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (10572436647311211059666885168806037041187378791299362514722648262595505615776 : Int) * 52858711372258135863217740345108096933750776846399270699562272197939662168255 = (10572436647311211059666885168806037041187378791299362514722648262595505615776 : Int) * 52858711372258135863217740345108096933750776846399270699562272197939662168255 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G038082P06LogY ^ 2) * q11EdgeS002G038082P06LogH3)) = q11EdgeS002G038082P06LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G038082P06LogY ^ 2) 2 3 q11EdgeS002G038082P06LogH3 q11EdgeS002G038082P06LogH2 q11EdgeS002G038082P06LogH3_exact hBridge32
theorem q11EdgeS002G038082P06LogH1_exact : hsum (q11EdgeS002G038082P06LogY ^ 2) 1 5 = q11EdgeS002G038082P06LogH1 := by
  have hBridge1 : q11EdgeS002G038082P06LogY = N3.frac (-20886073495) (2178137182057) := rfl
  have hInt2 : (2178137182057 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2178137182057 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4744281583859208762751249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-20886073495 : Int) * (-20886073495 : Int) * (4744281583859208762751249 : Int) = (436228066038541515025 : Int) * 2178137182057 * 2178137182057 := rfl
  have hBridge6 : (q11EdgeS002G038082P06LogY * q11EdgeS002G038082P06LogY) = N3.frac (436228066038541515025) (4744281583859208762751249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G038082P06LogY ^ 2) = (q11EdgeS002G038082P06LogY * q11EdgeS002G038082P06LogY) := pow_two q11EdgeS002G038082P06LogY
  have hBridge8 : (q11EdgeS002G038082P06LogY ^ 2) = N3.frac (436228066038541515025) (4744281583859208762751249) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G038082P06LogH1 = N3.frac (16719363126047300920722581950806539671327887780257067216933479987011021501855240360770853281486166913) (50155322181986719819311804151466615350887365328692198709736226608174489864193651451275917502909880099) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G038082P06LogH2 = N3.frac (10572436647311211059666885168806037041187378791299362514722648262595505615776) (52858711372258135863217740345108096933750776846399270699562272197939662168255) := rfl
  have hInt19 : (4744281583859208762751249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (52858711372258135863217740345108096933750776846399270699562272197939662168255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (50155322181986719819311804151466615350887365328692198709736226608174489864193651451275917502909880099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (436228066038541515025 : Int) * (10572436647311211059666885168806037041187378791299362514722648262595505615776 : Int) * (50155322181986719819311804151466615350887365328692198709736226608174489864193651451275917502909880099 : Int) = (922398718394314285313900317667887698766004026334313688071117619524880457356543678880780516206880 : Int) * 4744281583859208762751249 * 52858711372258135863217740345108096933750776846399270699562272197939662168255 := rfl
  have hBridge23 : ((q11EdgeS002G038082P06LogY ^ 2) * q11EdgeS002G038082P06LogH2) = N3.frac (922398718394314285313900317667887698766004026334313688071117619524880457356543678880780516206880) (50155322181986719819311804151466615350887365328692198709736226608174489864193651451275917502909880099) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (50155322181986719819311804151466615350887365328692198709736226608174489864193651451275917502909880099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (50155322181986719819311804151466615350887365328692198709736226608174489864193651451275917502909880099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 50155322181986719819311804151466615350887365328692198709736226608174489864193651451275917502909880099 + (922398718394314285313900317667887698766004026334313688071117619524880457356543678880780516206880 : Int) * 3) * (50155322181986719819311804151466615350887365328692198709736226608174489864193651451275917502909880099 : Int) = (16719363126047300920722581950806539671327887780257067216933479987011021501855240360770853281486166913 : Int) * 3 * 50155322181986719819311804151466615350887365328692198709736226608174489864193651451275917502909880099 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G038082P06LogY ^ 2) * q11EdgeS002G038082P06LogH2)) = N3.frac (16719363126047300920722581950806539671327887780257067216933479987011021501855240360770853281486166913) (50155322181986719819311804151466615350887365328692198709736226608174489864193651451275917502909880099) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (50155322181986719819311804151466615350887365328692198709736226608174489864193651451275917502909880099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (50155322181986719819311804151466615350887365328692198709736226608174489864193651451275917502909880099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (16719363126047300920722581950806539671327887780257067216933479987011021501855240360770853281486166913 : Int) * 50155322181986719819311804151466615350887365328692198709736226608174489864193651451275917502909880099 = (16719363126047300920722581950806539671327887780257067216933479987011021501855240360770853281486166913 : Int) * 50155322181986719819311804151466615350887365328692198709736226608174489864193651451275917502909880099 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G038082P06LogY ^ 2) * q11EdgeS002G038082P06LogH2)) = q11EdgeS002G038082P06LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G038082P06LogY ^ 2) 1 4 q11EdgeS002G038082P06LogH2 q11EdgeS002G038082P06LogH1 q11EdgeS002G038082P06LogH2_exact hBridge32
theorem q11EdgeS002G038082P06LogH0_exact : hsum (q11EdgeS002G038082P06LogY ^ 2) 0 6 = q11EdgeS002G038082P06LogH0 := by
  have hBridge1 : q11EdgeS002G038082P06LogY = N3.frac (-20886073495) (2178137182057) := rfl
  have hInt2 : (2178137182057 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2178137182057 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4744281583859208762751249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-20886073495 : Int) * (-20886073495 : Int) * (4744281583859208762751249 : Int) = (436228066038541515025 : Int) * 2178137182057 * 2178137182057 := rfl
  have hBridge6 : (q11EdgeS002G038082P06LogY * q11EdgeS002G038082P06LogY) = N3.frac (436228066038541515025) (4744281583859208762751249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G038082P06LogY ^ 2) = (q11EdgeS002G038082P06LogY * q11EdgeS002G038082P06LogY) := pow_two q11EdgeS002G038082P06LogY
  have hBridge8 : (q11EdgeS002G038082P06LogY ^ 2) = N3.frac (436228066038541515025) (4744281583859208762751249) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G038082P06LogH0 = N3.frac (237958264815966733224607461854857329432733364097456269211387531319421823111849588394174008551586486020093369592488178999861476) (237950971360524861506717164040593105863066274653258411895624072133341935712165804745169409988178593919632827942573771952493651) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G038082P06LogH1 = N3.frac (16719363126047300920722581950806539671327887780257067216933479987011021501855240360770853281486166913) (50155322181986719819311804151466615350887365328692198709736226608174489864193651451275917502909880099) := rfl
  have hInt19 : (4744281583859208762751249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (50155322181986719819311804151466615350887365328692198709736226608174489864193651451275917502909880099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (237950971360524861506717164040593105863066274653258411895624072133341935712165804745169409988178593919632827942573771952493651 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (436228066038541515025 : Int) * (16719363126047300920722581950806539671327887780257067216933479987011021501855240360770853281486166913 : Int) * (237950971360524861506717164040593105863066274653258411895624072133341935712165804745169409988178593919632827942573771952493651 : Int) = (7293455441871717890297814264223569667089444197857315763459186079887399683783649004598563407892100460541649914407047367825 : Int) * 4744281583859208762751249 * 50155322181986719819311804151466615350887365328692198709736226608174489864193651451275917502909880099 := rfl
  have hBridge23 : ((q11EdgeS002G038082P06LogY ^ 2) * q11EdgeS002G038082P06LogH1) = N3.frac (7293455441871717890297814264223569667089444197857315763459186079887399683783649004598563407892100460541649914407047367825) (237950971360524861506717164040593105863066274653258411895624072133341935712165804745169409988178593919632827942573771952493651) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (237950971360524861506717164040593105863066274653258411895624072133341935712165804745169409988178593919632827942573771952493651 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (237950971360524861506717164040593105863066274653258411895624072133341935712165804745169409988178593919632827942573771952493651 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 237950971360524861506717164040593105863066274653258411895624072133341935712165804745169409988178593919632827942573771952493651 + (7293455441871717890297814264223569667089444197857315763459186079887399683783649004598563407892100460541649914407047367825 : Int) * 1) * (237950971360524861506717164040593105863066274653258411895624072133341935712165804745169409988178593919632827942573771952493651 : Int) = (237958264815966733224607461854857329432733364097456269211387531319421823111849588394174008551586486020093369592488178999861476 : Int) * 1 * 237950971360524861506717164040593105863066274653258411895624072133341935712165804745169409988178593919632827942573771952493651 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G038082P06LogY ^ 2) * q11EdgeS002G038082P06LogH1)) = N3.frac (237958264815966733224607461854857329432733364097456269211387531319421823111849588394174008551586486020093369592488178999861476) (237950971360524861506717164040593105863066274653258411895624072133341935712165804745169409988178593919632827942573771952493651) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (237950971360524861506717164040593105863066274653258411895624072133341935712165804745169409988178593919632827942573771952493651 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (237950971360524861506717164040593105863066274653258411895624072133341935712165804745169409988178593919632827942573771952493651 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (237958264815966733224607461854857329432733364097456269211387531319421823111849588394174008551586486020093369592488178999861476 : Int) * 237950971360524861506717164040593105863066274653258411895624072133341935712165804745169409988178593919632827942573771952493651 = (237958264815966733224607461854857329432733364097456269211387531319421823111849588394174008551586486020093369592488178999861476 : Int) * 237950971360524861506717164040593105863066274653258411895624072133341935712165804745169409988178593919632827942573771952493651 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G038082P06LogY ^ 2) * q11EdgeS002G038082P06LogH1)) = q11EdgeS002G038082P06LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G038082P06LogY ^ 2) 0 5 q11EdgeS002G038082P06LogH1 q11EdgeS002G038082P06LogH0 q11EdgeS002G038082P06LogH1_exact hBridge32
theorem q11EdgeS002G038082P06LogP0_exact : (q11EdgeS002G038082P06LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G038082P06LogP0 := by
  have hBridge1 : q11EdgeS002G038082P06LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G038082P06LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G038082P06LogP1_exact : (q11EdgeS002G038082P06LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G038082P06LogP1 := by
  have hBridge1 : q11EdgeS002G038082P06LogP1 = N3.frac (436228066038541515025) (4744281583859208762751249) := rfl
  have hBridge2 : q11EdgeS002G038082P06LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G038082P06LogY = N3.frac (-20886073495) (2178137182057) := rfl
  have hInt4 : (2178137182057 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2178137182057 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4744281583859208762751249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-20886073495 : Int) * (-20886073495 : Int) * (4744281583859208762751249 : Int) = (436228066038541515025 : Int) * 2178137182057 * 2178137182057 := rfl
  have hBridge8 : (q11EdgeS002G038082P06LogY * q11EdgeS002G038082P06LogY) = N3.frac (436228066038541515025) (4744281583859208762751249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G038082P06LogY ^ 2) = (q11EdgeS002G038082P06LogY * q11EdgeS002G038082P06LogY) := pow_two q11EdgeS002G038082P06LogY
  have hBridge10 : (q11EdgeS002G038082P06LogY ^ 2) = N3.frac (436228066038541515025) (4744281583859208762751249) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4744281583859208762751249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4744281583859208762751249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (436228066038541515025 : Int) * (4744281583859208762751249 : Int) = (436228066038541515025 : Int) * 1 * 4744281583859208762751249 := rfl
  have hBridge15 : (q11EdgeS002G038082P06LogP0 * (q11EdgeS002G038082P06LogY ^ 2)) = N3.frac (436228066038541515025) (4744281583859208762751249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4744281583859208762751249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4744281583859208762751249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (436228066038541515025 : Int) * 4744281583859208762751249 = (436228066038541515025 : Int) * 4744281583859208762751249 := rfl
  have hBridge19 : (q11EdgeS002G038082P06LogP0 * (q11EdgeS002G038082P06LogY ^ 2)) = q11EdgeS002G038082P06LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G038082P06LogY ^ 2) 0 q11EdgeS002G038082P06LogP0 q11EdgeS002G038082P06LogP1 q11EdgeS002G038082P06LogP0_exact hBridge19
theorem q11EdgeS002G038082P06LogP2_exact : (q11EdgeS002G038082P06LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G038082P06LogP2 := by
  have hBridge1 : q11EdgeS002G038082P06LogP2 = N3.frac (190294925599726137121616831680422300750625) (22508207746945642507884173779882866091051851060001) := rfl
  have hBridge2 : q11EdgeS002G038082P06LogP1 = N3.frac (436228066038541515025) (4744281583859208762751249) := rfl
  have hBridge3 : q11EdgeS002G038082P06LogY = N3.frac (-20886073495) (2178137182057) := rfl
  have hInt4 : (2178137182057 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2178137182057 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4744281583859208762751249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-20886073495 : Int) * (-20886073495 : Int) * (4744281583859208762751249 : Int) = (436228066038541515025 : Int) * 2178137182057 * 2178137182057 := rfl
  have hBridge8 : (q11EdgeS002G038082P06LogY * q11EdgeS002G038082P06LogY) = N3.frac (436228066038541515025) (4744281583859208762751249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G038082P06LogY ^ 2) = (q11EdgeS002G038082P06LogY * q11EdgeS002G038082P06LogY) := pow_two q11EdgeS002G038082P06LogY
  have hBridge10 : (q11EdgeS002G038082P06LogY ^ 2) = N3.frac (436228066038541515025) (4744281583859208762751249) := hBridge9.trans hBridge8
  have hInt11 : (4744281583859208762751249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4744281583859208762751249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (22508207746945642507884173779882866091051851060001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (436228066038541515025 : Int) * (436228066038541515025 : Int) * (22508207746945642507884173779882866091051851060001 : Int) = (190294925599726137121616831680422300750625 : Int) * 4744281583859208762751249 * 4744281583859208762751249 := rfl
  have hBridge15 : (q11EdgeS002G038082P06LogP1 * (q11EdgeS002G038082P06LogY ^ 2)) = N3.frac (190294925599726137121616831680422300750625) (22508207746945642507884173779882866091051851060001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (22508207746945642507884173779882866091051851060001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (22508207746945642507884173779882866091051851060001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (190294925599726137121616831680422300750625 : Int) * 22508207746945642507884173779882866091051851060001 = (190294925599726137121616831680422300750625 : Int) * 22508207746945642507884173779882866091051851060001 := rfl
  have hBridge19 : (q11EdgeS002G038082P06LogP1 * (q11EdgeS002G038082P06LogY ^ 2)) = q11EdgeS002G038082P06LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G038082P06LogY ^ 2) 1 q11EdgeS002G038082P06LogP1 q11EdgeS002G038082P06LogP2 q11EdgeS002G038082P06LogP1_exact hBridge19
theorem q11EdgeS002G038082P06LogP3_exact : (q11EdgeS002G038082P06LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G038082P06LogP3 := by
  have hBridge1 : q11EdgeS002G038082P06LogP3 = N3.frac (83011987371316677660396819326756155690219384143975282215640625) (106785275499511385582258061303248680674243993629089435756691458985736691249) := rfl
  have hBridge2 : q11EdgeS002G038082P06LogP2 = N3.frac (190294925599726137121616831680422300750625) (22508207746945642507884173779882866091051851060001) := rfl
  have hBridge3 : q11EdgeS002G038082P06LogY = N3.frac (-20886073495) (2178137182057) := rfl
  have hInt4 : (2178137182057 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2178137182057 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4744281583859208762751249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-20886073495 : Int) * (-20886073495 : Int) * (4744281583859208762751249 : Int) = (436228066038541515025 : Int) * 2178137182057 * 2178137182057 := rfl
  have hBridge8 : (q11EdgeS002G038082P06LogY * q11EdgeS002G038082P06LogY) = N3.frac (436228066038541515025) (4744281583859208762751249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G038082P06LogY ^ 2) = (q11EdgeS002G038082P06LogY * q11EdgeS002G038082P06LogY) := pow_two q11EdgeS002G038082P06LogY
  have hBridge10 : (q11EdgeS002G038082P06LogY ^ 2) = N3.frac (436228066038541515025) (4744281583859208762751249) := hBridge9.trans hBridge8
  have hInt11 : (22508207746945642507884173779882866091051851060001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4744281583859208762751249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (106785275499511385582258061303248680674243993629089435756691458985736691249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (190294925599726137121616831680422300750625 : Int) * (436228066038541515025 : Int) * (106785275499511385582258061303248680674243993629089435756691458985736691249 : Int) = (83011987371316677660396819326756155690219384143975282215640625 : Int) * 22508207746945642507884173779882866091051851060001 * 4744281583859208762751249 := rfl
  have hBridge15 : (q11EdgeS002G038082P06LogP2 * (q11EdgeS002G038082P06LogY ^ 2)) = N3.frac (83011987371316677660396819326756155690219384143975282215640625) (106785275499511385582258061303248680674243993629089435756691458985736691249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (106785275499511385582258061303248680674243993629089435756691458985736691249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (106785275499511385582258061303248680674243993629089435756691458985736691249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (83011987371316677660396819326756155690219384143975282215640625 : Int) * 106785275499511385582258061303248680674243993629089435756691458985736691249 = (83011987371316677660396819326756155690219384143975282215640625 : Int) * 106785275499511385582258061303248680674243993629089435756691458985736691249 := rfl
  have hBridge19 : (q11EdgeS002G038082P06LogP2 * (q11EdgeS002G038082P06LogY ^ 2)) = q11EdgeS002G038082P06LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G038082P06LogY ^ 2) 2 q11EdgeS002G038082P06LogP2 q11EdgeS002G038082P06LogP3 q11EdgeS002G038082P06LogP2_exact hBridge19
theorem q11EdgeS002G038082P06LogP4_exact : (q11EdgeS002G038082P06LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G038082P06LogP4 := by
  have hBridge1 : q11EdgeS002G038082P06LogP4 = N3.frac (36212158709005305927867021273543525709883679819883232552264374897523978438437890625) (506619415979663836558705092439056720716033993219113118280163905133075655193875267184605227302120001) := rfl
  have hBridge2 : q11EdgeS002G038082P06LogP3 = N3.frac (83011987371316677660396819326756155690219384143975282215640625) (106785275499511385582258061303248680674243993629089435756691458985736691249) := rfl
  have hBridge3 : q11EdgeS002G038082P06LogY = N3.frac (-20886073495) (2178137182057) := rfl
  have hInt4 : (2178137182057 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2178137182057 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4744281583859208762751249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-20886073495 : Int) * (-20886073495 : Int) * (4744281583859208762751249 : Int) = (436228066038541515025 : Int) * 2178137182057 * 2178137182057 := rfl
  have hBridge8 : (q11EdgeS002G038082P06LogY * q11EdgeS002G038082P06LogY) = N3.frac (436228066038541515025) (4744281583859208762751249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G038082P06LogY ^ 2) = (q11EdgeS002G038082P06LogY * q11EdgeS002G038082P06LogY) := pow_two q11EdgeS002G038082P06LogY
  have hBridge10 : (q11EdgeS002G038082P06LogY ^ 2) = N3.frac (436228066038541515025) (4744281583859208762751249) := hBridge9.trans hBridge8
  have hInt11 : (106785275499511385582258061303248680674243993629089435756691458985736691249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4744281583859208762751249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (506619415979663836558705092439056720716033993219113118280163905133075655193875267184605227302120001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (83011987371316677660396819326756155690219384143975282215640625 : Int) * (436228066038541515025 : Int) * (506619415979663836558705092439056720716033993219113118280163905133075655193875267184605227302120001 : Int) = (36212158709005305927867021273543525709883679819883232552264374897523978438437890625 : Int) * 106785275499511385582258061303248680674243993629089435756691458985736691249 * 4744281583859208762751249 := rfl
  have hBridge15 : (q11EdgeS002G038082P06LogP3 * (q11EdgeS002G038082P06LogY ^ 2)) = N3.frac (36212158709005305927867021273543525709883679819883232552264374897523978438437890625) (506619415979663836558705092439056720716033993219113118280163905133075655193875267184605227302120001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (506619415979663836558705092439056720716033993219113118280163905133075655193875267184605227302120001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (506619415979663836558705092439056720716033993219113118280163905133075655193875267184605227302120001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (36212158709005305927867021273543525709883679819883232552264374897523978438437890625 : Int) * 506619415979663836558705092439056720716033993219113118280163905133075655193875267184605227302120001 = (36212158709005305927867021273543525709883679819883232552264374897523978438437890625 : Int) * 506619415979663836558705092439056720716033993219113118280163905133075655193875267184605227302120001 := rfl
  have hBridge19 : (q11EdgeS002G038082P06LogP3 * (q11EdgeS002G038082P06LogY ^ 2)) = q11EdgeS002G038082P06LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G038082P06LogY ^ 2) 3 q11EdgeS002G038082P06LogP3 q11EdgeS002G038082P06LogP4 q11EdgeS002G038082P06LogP3_exact hBridge19
theorem q11EdgeS002G038082P06LogP5_exact : (q11EdgeS002G038082P06LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G038082P06LogP5 := by
  have hBridge1 : q11EdgeS002G038082P06LogP5 = N3.frac (15796759960710112847622578796562357553860107163929846518882851083404499805710614338746111249052744140625) (2403545165257826883906233980208011170334002774275337493895192647811534704163290957021913232203824181006392201440139110631249) := rfl
  have hBridge2 : q11EdgeS002G038082P06LogP4 = N3.frac (36212158709005305927867021273543525709883679819883232552264374897523978438437890625) (506619415979663836558705092439056720716033993219113118280163905133075655193875267184605227302120001) := rfl
  have hBridge3 : q11EdgeS002G038082P06LogY = N3.frac (-20886073495) (2178137182057) := rfl
  have hInt4 : (2178137182057 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2178137182057 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4744281583859208762751249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-20886073495 : Int) * (-20886073495 : Int) * (4744281583859208762751249 : Int) = (436228066038541515025 : Int) * 2178137182057 * 2178137182057 := rfl
  have hBridge8 : (q11EdgeS002G038082P06LogY * q11EdgeS002G038082P06LogY) = N3.frac (436228066038541515025) (4744281583859208762751249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G038082P06LogY ^ 2) = (q11EdgeS002G038082P06LogY * q11EdgeS002G038082P06LogY) := pow_two q11EdgeS002G038082P06LogY
  have hBridge10 : (q11EdgeS002G038082P06LogY ^ 2) = N3.frac (436228066038541515025) (4744281583859208762751249) := hBridge9.trans hBridge8
  have hInt11 : (506619415979663836558705092439056720716033993219113118280163905133075655193875267184605227302120001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4744281583859208762751249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2403545165257826883906233980208011170334002774275337493895192647811534704163290957021913232203824181006392201440139110631249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (36212158709005305927867021273543525709883679819883232552264374897523978438437890625 : Int) * (436228066038541515025 : Int) * (2403545165257826883906233980208011170334002774275337493895192647811534704163290957021913232203824181006392201440139110631249 : Int) = (15796759960710112847622578796562357553860107163929846518882851083404499805710614338746111249052744140625 : Int) * 506619415979663836558705092439056720716033993219113118280163905133075655193875267184605227302120001 * 4744281583859208762751249 := rfl
  have hBridge15 : (q11EdgeS002G038082P06LogP4 * (q11EdgeS002G038082P06LogY ^ 2)) = N3.frac (15796759960710112847622578796562357553860107163929846518882851083404499805710614338746111249052744140625) (2403545165257826883906233980208011170334002774275337493895192647811534704163290957021913232203824181006392201440139110631249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2403545165257826883906233980208011170334002774275337493895192647811534704163290957021913232203824181006392201440139110631249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2403545165257826883906233980208011170334002774275337493895192647811534704163290957021913232203824181006392201440139110631249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (15796759960710112847622578796562357553860107163929846518882851083404499805710614338746111249052744140625 : Int) * 2403545165257826883906233980208011170334002774275337493895192647811534704163290957021913232203824181006392201440139110631249 = (15796759960710112847622578796562357553860107163929846518882851083404499805710614338746111249052744140625 : Int) * 2403545165257826883906233980208011170334002774275337493895192647811534704163290957021913232203824181006392201440139110631249 := rfl
  have hBridge19 : (q11EdgeS002G038082P06LogP4 * (q11EdgeS002G038082P06LogY ^ 2)) = q11EdgeS002G038082P06LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G038082P06LogY ^ 2) 4 q11EdgeS002G038082P06LogP4 q11EdgeS002G038082P06LogP5 q11EdgeS002G038082P06LogP4_exact hBridge19
theorem q11EdgeS002G038082P06LogP6_exact : (q11EdgeS002G038082P06LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G038082P06LogP6 := by
  have hBridge1 : q11EdgeS002G038082P06LogP6 = N3.frac (6890990047335639575532177470343095840337839904685383473615810926333016997188389106077490198533886594823363636563379150390625) (11403095063506546599576548720775824115398417472207527677288264836682713401556175036029452578965167007403706526575334929168541812280126558526353180001) := rfl
  have hBridge2 : q11EdgeS002G038082P06LogP5 = N3.frac (15796759960710112847622578796562357553860107163929846518882851083404499805710614338746111249052744140625) (2403545165257826883906233980208011170334002774275337493895192647811534704163290957021913232203824181006392201440139110631249) := rfl
  have hBridge3 : q11EdgeS002G038082P06LogY = N3.frac (-20886073495) (2178137182057) := rfl
  have hInt4 : (2178137182057 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2178137182057 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4744281583859208762751249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-20886073495 : Int) * (-20886073495 : Int) * (4744281583859208762751249 : Int) = (436228066038541515025 : Int) * 2178137182057 * 2178137182057 := rfl
  have hBridge8 : (q11EdgeS002G038082P06LogY * q11EdgeS002G038082P06LogY) = N3.frac (436228066038541515025) (4744281583859208762751249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G038082P06LogY ^ 2) = (q11EdgeS002G038082P06LogY * q11EdgeS002G038082P06LogY) := pow_two q11EdgeS002G038082P06LogY
  have hBridge10 : (q11EdgeS002G038082P06LogY ^ 2) = N3.frac (436228066038541515025) (4744281583859208762751249) := hBridge9.trans hBridge8
  have hInt11 : (2403545165257826883906233980208011170334002774275337493895192647811534704163290957021913232203824181006392201440139110631249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4744281583859208762751249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (11403095063506546599576548720775824115398417472207527677288264836682713401556175036029452578965167007403706526575334929168541812280126558526353180001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (15796759960710112847622578796562357553860107163929846518882851083404499805710614338746111249052744140625 : Int) * (436228066038541515025 : Int) * (11403095063506546599576548720775824115398417472207527677288264836682713401556175036029452578965167007403706526575334929168541812280126558526353180001 : Int) = (6890990047335639575532177470343095840337839904685383473615810926333016997188389106077490198533886594823363636563379150390625 : Int) * 2403545165257826883906233980208011170334002774275337493895192647811534704163290957021913232203824181006392201440139110631249 * 4744281583859208762751249 := rfl
  have hBridge15 : (q11EdgeS002G038082P06LogP5 * (q11EdgeS002G038082P06LogY ^ 2)) = N3.frac (6890990047335639575532177470343095840337839904685383473615810926333016997188389106077490198533886594823363636563379150390625) (11403095063506546599576548720775824115398417472207527677288264836682713401556175036029452578965167007403706526575334929168541812280126558526353180001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (11403095063506546599576548720775824115398417472207527677288264836682713401556175036029452578965167007403706526575334929168541812280126558526353180001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (11403095063506546599576548720775824115398417472207527677288264836682713401556175036029452578965167007403706526575334929168541812280126558526353180001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (6890990047335639575532177470343095840337839904685383473615810926333016997188389106077490198533886594823363636563379150390625 : Int) * 11403095063506546599576548720775824115398417472207527677288264836682713401556175036029452578965167007403706526575334929168541812280126558526353180001 = (6890990047335639575532177470343095840337839904685383473615810926333016997188389106077490198533886594823363636563379150390625 : Int) * 11403095063506546599576548720775824115398417472207527677288264836682713401556175036029452578965167007403706526575334929168541812280126558526353180001 := rfl
  have hBridge19 : (q11EdgeS002G038082P06LogP5 * (q11EdgeS002G038082P06LogY ^ 2)) = q11EdgeS002G038082P06LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G038082P06LogY ^ 2) 5 q11EdgeS002G038082P06LogP5 q11EdgeS002G038082P06LogP6 q11EdgeS002G038082P06LogP5_exact hBridge19
def q11EdgeS002G038082P06LogPositive : QI := ⟨((741036389217 : Rat) / 1099511627776), ((741036389219 : Rat) / 1099511627776)⟩
theorem q11EdgeS002G038082P06LogPositive_exact : logPos q11EdgeS002G038082P06LogArgument q11EdgeS002G038082P06LogK = q11EdgeS002G038082P06LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G038082P06LogArgument q11EdgeS002G038082P06LogK q11EdgeS002G038082P06LogDown q11EdgeS002G038082P06LogUp q11EdgeS002G038082P06LogY q11EdgeS002G038082P06LogH0 q11EdgeS002G038082P06LogP6 q11EdgeS002G038082P06LogPositive
    q11EdgeS002G038082P06LogDown_exact q11EdgeS002G038082P06LogUp_exact q11EdgeS002G038082P06LogY_exact q11EdgeS002G038082P06LogH0_exact q11EdgeS002G038082P06LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G038082P06LogDown = N3.frac (1078625554281) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G038082P06LogUp = N3.frac (539312777141) (549755813888) := rfl
  have hBridge6 : q11EdgeS002G038082P06LogY = N3.frac (-20886073495) (2178137182057) := rfl
  have hBridge7 : q11EdgeS002G038082P06LogH0 = N3.frac (237958264815966733224607461854857329432733364097456269211387531319421823111849588394174008551586486020093369592488178999861476) (237950971360524861506717164040593105863066274653258411895624072133341935712165804745169409988178593919632827942573771952493651) := rfl
  have hBridge8 : q11EdgeS002G038082P06LogP6 = N3.frac (6890990047335639575532177470343095840337839904685383473615810926333016997188389106077490198533886594823363636563379150390625) (11403095063506546599576548720775824115398417472207527677288264836682713401556175036029452578965167007403706526575334929168541812280126558526353180001) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1078625554281 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1078625554280 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G038082P06LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (2178137182057 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2178137182056 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-20886073495 : Int) * 1 < (0 : Int) * 2178137182057 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 20886073494 rfl
  have hBridge16 : q11EdgeS002G038082P06LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS002G038082P06LogY) = N3.frac (20886073495) (2178137182057) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-20886073495) (2178137182057))
  have hInt18 : (2178137182057 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (237950971360524861506717164040593105863066274653258411895624072133341935712165804745169409988178593919632827942573771952493651 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (518289858226939533250731114860292079563520660386681082059365624085932704206122479399998977654728632242157562182947564660441863863323620107 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-20886073495 : Int) * (237958264815966733224607461854857329432733364097456269211387531319421823111849588394174008551586486020093369592488178999861476 : Int) * (518289858226939533250731114860292079563520660386681082059365624085932704206122479399998977654728632242157562182947564660441863863323620107 : Int) = (-4970013807688953839604209790825959205271495701278065981297545670064058518420980108586217372427193845864460164070906306509822382555178620 : Int) * 2178137182057 * 237950971360524861506717164040593105863066274653258411895624072133341935712165804745169409988178593919632827942573771952493651 := rfl
  have hBridge22 : (q11EdgeS002G038082P06LogY * q11EdgeS002G038082P06LogH0) = N3.frac (-4970013807688953839604209790825959205271495701278065981297545670064058518420980108586217372427193845864460164070906306509822382555178620) (518289858226939533250731114860292079563520660386681082059365624085932704206122479399998977654728632242157562182947564660441863863323620107) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (518289858226939533250731114860292079563520660386681082059365624085932704206122479399998977654728632242157562182947564660441863863323620107 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (518289858226939533250731114860292079563520660386681082059365624085932704206122479399998977654728632242157562182947564660441863863323620107 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-4970013807688953839604209790825959205271495701278065981297545670064058518420980108586217372427193845864460164070906306509822382555178620 : Int) * (518289858226939533250731114860292079563520660386681082059365624085932704206122479399998977654728632242157562182947564660441863863323620107 : Int) = (-9940027615377907679208419581651918410542991402556131962595091340128117036841960217172434744854387691728920328141812613019644765110357240 : Int) * 1 * 518289858226939533250731114860292079563520660386681082059365624085932704206122479399998977654728632242157562182947564660441863863323620107 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS002G038082P06LogY * q11EdgeS002G038082P06LogH0)) = N3.frac (-9940027615377907679208419581651918410542991402556131962595091340128117036841960217172434744854387691728920328141812613019644765110357240) (518289858226939533250731114860292079563520660386681082059365624085932704206122479399998977654728632242157562182947564660441863863323620107) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2178137182057 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (11403095063506546599576548720775824115398417472207527677288264836682713401556175036029452578965167007403706526575334929168541812280126558526353180001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (24837505348354236867573219380132221669525773814751377450111495650647206692270116171564642286403500138666696989571819405340131357011614740091916202060119028442057 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (20886073495 : Int) * (6890990047335639575532177470343095840337839904685383473615810926333016997188389106077490198533886594823363636563379150390625 : Int) * (24837505348354236867573219380132221669525773814751377450111495650647206692270116171564642286403500138666696989571819405340131357011614740091916202060119028442057 : Int) = (143925724581965697107395662382969082587124909878802714082198220401415423848360903230191811451720896667476059456373206160609251708984375 : Int) * 2178137182057 * 11403095063506546599576548720775824115398417472207527677288264836682713401556175036029452578965167007403706526575334929168541812280126558526353180001 := rfl
  have hBridge32 : ((-q11EdgeS002G038082P06LogY) * q11EdgeS002G038082P06LogP6) = N3.frac (143925724581965697107395662382969082587124909878802714082198220401415423848360903230191811451720896667476059456373206160609251708984375) (24837505348354236867573219380132221669525773814751377450111495650647206692270116171564642286403500138666696989571819405340131357011614740091916202060119028442057) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (2178137182057 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (2178137182057 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (4744281583859208762751249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-20886073495 : Int) * (-20886073495 : Int) * (4744281583859208762751249 : Int) = (436228066038541515025 : Int) * 2178137182057 * 2178137182057 := rfl
  have hBridge37 : (q11EdgeS002G038082P06LogY * q11EdgeS002G038082P06LogY) = N3.frac (436228066038541515025) (4744281583859208762751249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS002G038082P06LogY ^ 2) = (q11EdgeS002G038082P06LogY * q11EdgeS002G038082P06LogY) := pow_two q11EdgeS002G038082P06LogY
  have hBridge39 : (q11EdgeS002G038082P06LogY ^ 2) = N3.frac (436228066038541515025) (4744281583859208762751249) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (4744281583859208762751249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (4744281583859208762751249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 4744281583859208762751249 - (436228066038541515025 : Int) * 1) * (4744281583859208762751249 : Int) = (4743845355793170221236224 : Int) * 1 * 4744281583859208762751249 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS002G038082P06LogY ^ 2)) = N3.frac (4743845355793170221236224) (4744281583859208762751249) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (24837505348354236867573219380132221669525773814751377450111495650647206692270116171564642286403500138666696989571819405340131357011614740091916202060119028442057 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (4744281583859208762751249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (24835221584894623456481834856524119865339725979500954110439175089489469684800372097304459604134196251792150666340908286456974529270799785240899812010494873567232 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (4743845355793170221236224 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (143925724581965697107395662382969082587124909878802714082198220401415423848360903230191811451720896667476059456373206160609251708984375 : Int) * 4744281583859208762751249 * (24835221584894623456481834856524119865339725979500954110439175089489469684800372097304459604134196251792150666340908286456974529270799785240899812010494873567232 : Int) = (143925724581965697107395662382969082587124909878802714082198220401415423848360903230191811451720896667476059456373206160609251708984375 : Int) * 24837505348354236867573219380132221669525773814751377450111495650647206692270116171564642286403500138666696989571819405340131357011614740091916202060119028442057 * (4743845355793170221236224 : Int) := rfl
  have hBridge50 : (((-q11EdgeS002G038082P06LogY) * q11EdgeS002G038082P06LogP6) / ((1 : Rat) - (q11EdgeS002G038082P06LogY ^ 2))) = N3.frac (143925724581965697107395662382969082587124909878802714082198220401415423848360903230191811451720896667476059456373206160609251708984375) (24835221584894623456481834856524119865339725979500954110439175089489469684800372097304459604134196251792150666340908286456974529270799785240899812010494873567232) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (24835221584894623456481834856524119865339725979500954110439175089489469684800372097304459604134196251792150666340908286456974529270799785240899812010494873567232 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (12417610792447311728240917428262059932669862989750477055219587544744734842400186048652229802067098125896075333170454143228487264635399892620449906005247436783616 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (143925724581965697107395662382969082587124909878802714082198220401415423848360903230191811451720896667476059456373206160609251708984375 : Int) * (12417610792447311728240917428262059932669862989750477055219587544744734842400186048652229802067098125896075333170454143228487264635399892620449906005247436783616 : Int) = (143925724581965697107395662382969082587124909878802714082198220401415423848360903230191811451720896667476059456373206160609251708984375 : Int) * 1 * 24835221584894623456481834856524119865339725979500954110439175089489469684800372097304459604134196251792150666340908286456974529270799785240899812010494873567232 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS002G038082P06LogY) * q11EdgeS002G038082P06LogP6) / ((1 : Rat) - (q11EdgeS002G038082P06LogY ^ 2)))) = N3.frac (143925724581965697107395662382969082587124909878802714082198220401415423848360903230191811451720896667476059456373206160609251708984375) (12417610792447311728240917428262059932669862989750477055219587544744734842400186048652229802067098125896075333170454143228487264635399892620449906005247436783616) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS002G038082P06LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS002G038082P06LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS002G038082P06LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS002G038082P06LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((539312777141 : Int) * 1099511627776 - (1078625554281 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS002G038082P06LogUp - q11EdgeS002G038082P06LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1078625554281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1078625554281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (1078625554281 : Int) = (1 : Int) * 1099511627776 * (1078625554281 : Int) := rfl
  have hBridge77 : ((q11EdgeS002G038082P06LogUp - q11EdgeS002G038082P06LogDown) / q11EdgeS002G038082P06LogDown) = N3.frac (1) (1078625554281) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (518289858226939533250731114860292079563520660386681082059365624085932704206122479399998977654728632242157562182947564660441863863323620107 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (12417610792447311728240917428262059932669862989750477055219587544744734842400186048652229802067098125896075333170454143228487264635399892620449906005247436783616 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (12417610792447311728240917428262059932669862989750477055219587544744734842400186048652229802067098125896075333170454143228487264635399892620449906005247436783616 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-9940027615377907679208419581651918410542991402556131962595091340128117036841960217172434744854387691728920328141812613019644765110357240 : Int) * 12417610792447311728240917428262059932669862989750477055219587544744734842400186048652229802067098125896075333170454143228487264635399892620449906005247436783616 - (143925724581965697107395662382969082587124909878802714082198220401415423848360903230191811451720896667476059456373206160609251708984375 : Int) * 518289858226939533250731114860292079563520660386681082059365624085932704206122479399998977654728632242157562182947564660441863863323620107) * (12417610792447311728240917428262059932669862989750477055219587544744734842400186048652229802067098125896075333170454143228487264635399892620449906005247436783616 : Int) = (-238151282018516908163713085466941079475526714319103482630205882854312026068450266342081375379347689142736488480990259965382833374661400382027614682146552765495 : Int) * 518289858226939533250731114860292079563520660386681082059365624085932704206122479399998977654728632242157562182947564660441863863323620107 * 12417610792447311728240917428262059932669862989750477055219587544744734842400186048652229802067098125896075333170454143228487264635399892620449906005247436783616 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS002G038082P06LogY * q11EdgeS002G038082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS002G038082P06LogY) * q11EdgeS002G038082P06LogP6) / ((1 : Rat) - (q11EdgeS002G038082P06LogY ^ 2))))) = N3.frac (-238151282018516908163713085466941079475526714319103482630205882854312026068450266342081375379347689142736488480990259965382833374661400382027614682146552765495) (12417610792447311728240917428262059932669862989750477055219587544744734842400186048652229802067098125896075333170454143228487264635399892620449906005247436783616) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS002G038082P06LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (12417610792447311728240917428262059932669862989750477055219587544744734842400186048652229802067098125896075333170454143228487264635399892620449906005247436783616 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (5921178241943031181450327600604085890135699744105566527948182842609755917739956878973116780313061774204290072045542785276645309751224466619706109049438208000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-238151282018516908163713085466941079475526714319103482630205882854312026068450266342081375379347689142736488480990259965382833374661400382027614682146552765495 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 12417610792447311728240917428262059932669862989750477055219587544744734842400186048652229802067098125896075333170454143228487264635399892620449906005247436783616) * (5921178241943031181450327600604085890135699744105566527948182842609755917739956878973116780313061774204290072045542785276645309751224466619706109049438208000000000000000000000 : Int) = (3990688623455565181848618375246749682585585469042507748869315661838968130307289604361509046834163179374152673756527524733939418127901411097170354157229504968239566334880832861 : Int) * 12417610792447311728240917428262059932669862989750477055219587544744734842400186048652229802067098125896075333170454143228487264635399892620449906005247436783616 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS002G038082P06LogY * q11EdgeS002G038082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS002G038082P06LogY) * q11EdgeS002G038082P06LogP6) / ((1 : Rat) - (q11EdgeS002G038082P06LogY ^ 2))))) + ((q11EdgeS002G038082P06LogK : Rat) * L2.lo)) = N3.frac (3990688623455565181848618375246749682585585469042507748869315661838968130307289604361509046834163179374152673756527524733939418127901411097170354157229504968239566334880832861) (5921178241943031181450327600604085890135699744105566527948182842609755917739956878973116780313061774204290072045542785276645309751224466619706109049438208000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (518289858226939533250731114860292079563520660386681082059365624085932704206122479399998977654728632242157562182947564660441863863323620107 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (12417610792447311728240917428262059932669862989750477055219587544744734842400186048652229802067098125896075333170454143228487264635399892620449906005247436783616 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (12417610792447311728240917428262059932669862989750477055219587544744734842400186048652229802067098125896075333170454143228487264635399892620449906005247436783616 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-9940027615377907679208419581651918410542991402556131962595091340128117036841960217172434744854387691728920328141812613019644765110357240 : Int) * 12417610792447311728240917428262059932669862989750477055219587544744734842400186048652229802067098125896075333170454143228487264635399892620449906005247436783616 + (143925724581965697107395662382969082587124909878802714082198220401415423848360903230191811451720896667476059456373206160609251708984375 : Int) * 518289858226939533250731114860292079563520660386681082059365624085932704206122479399998977654728632242157562182947564660441863863323620107) * (12417610792447311728240917428262059932669862989750477055219587544744734842400186048652229802067098125896075333170454143228487264635399892620449906005247436783616 : Int) = (-238151282018516908163712797615491915544132499527778716692040708604492268463022101945640572548499992420930028097367356523589498422542487635615293463643134796745 : Int) * 518289858226939533250731114860292079563520660386681082059365624085932704206122479399998977654728632242157562182947564660441863863323620107 * 12417610792447311728240917428262059932669862989750477055219587544744734842400186048652229802067098125896075333170454143228487264635399892620449906005247436783616 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS002G038082P06LogY * q11EdgeS002G038082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS002G038082P06LogY) * q11EdgeS002G038082P06LogP6) / ((1 : Rat) - (q11EdgeS002G038082P06LogY ^ 2))))) = N3.frac (-238151282018516908163712797615491915544132499527778716692040708604492268463022101945640572548499992420930028097367356523589498422542487635615293463643134796745) (12417610792447311728240917428262059932669862989750477055219587544744734842400186048652229802067098125896075333170454143228487264635399892620449906005247436783616) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (12417610792447311728240917428262059932669862989750477055219587544744734842400186048652229802067098125896075333170454143228487264635399892620449906005247436783616 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1078625554281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (4139203597482437242746972476087353310889954329916825685073195848248244947466728682884076600689032708632025111056818047742829088211799964206816635335082478927872 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-238151282018516908163712797615491915544132499527778716692040708604492268463022101945640572548499992420930028097367356523589498422542487635615293463643134796745 : Int) * 1078625554281 + (1 : Int) * 12417610792447311728240917428262059932669862989750477055219587544744734842400186048652229802067098125896075333170454143228487264635399892620449906005247436783616) * (4139203597482437242746972476087353310889954329916825685073195848248244947466728682884076600689032708632025111056818047742829088211799964206816635335082478927872 : Int) = (-79383760669001489753702955761263385687491096022877843578214470557556155968450720987234620148151055360957238124441450573142353906979095565731842969165108142403 : Int) * 12417610792447311728240917428262059932669862989750477055219587544744734842400186048652229802067098125896075333170454143228487264635399892620449906005247436783616 * 1078625554281 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS002G038082P06LogY * q11EdgeS002G038082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS002G038082P06LogY) * q11EdgeS002G038082P06LogP6) / ((1 : Rat) - (q11EdgeS002G038082P06LogY ^ 2))))) + ((q11EdgeS002G038082P06LogUp - q11EdgeS002G038082P06LogDown) / q11EdgeS002G038082P06LogDown)) = N3.frac (-79383760669001489753702955761263385687491096022877843578214470557556155968450720987234620148151055360957238124441450573142353906979095565731842969165108142403) (4139203597482437242746972476087353310889954329916825685073195848248244947466728682884076600689032708632025111056818047742829088211799964206816635335082478927872) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS002G038082P06LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (4139203597482437242746972476087353310889954329916825685073195848248244947466728682884076600689032708632025111056818047742829088211799964206816635335082478927872 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (1973726080647677060483442533534695296711899914701855509316060947536585305913318959657705593437687258068096690681847595092215103250408155539902036349812736000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-79383760669001489753702955761263385687491096022877843578214470557556155968450720987234620148151055360957238124441450573142353906979095565731842969165108142403 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 4139203597482437242746972476087353310889954329916825685073195848248244947466728682884076600689032708632025111056818047742829088211799964206816635335082478927872) * (1973726080647677060483442533534695296711899914701855509316060947536585305913318959657705593437687258068096690681847595092215103250408155539902036349812736000000000000000000000 : Int) = (1330229541153684913501614817279349934971335741877899999997618264043857213279169511682362504063233326126635874427729005483417886987155162161717983182403055673290887343777538273 : Int) * 4139203597482437242746972476087353310889954329916825685073195848248244947466728682884076600689032708632025111056818047742829088211799964206816635335082478927872 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS002G038082P06LogY * q11EdgeS002G038082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS002G038082P06LogY) * q11EdgeS002G038082P06LogP6) / ((1 : Rat) - (q11EdgeS002G038082P06LogY ^ 2))))) + ((q11EdgeS002G038082P06LogUp - q11EdgeS002G038082P06LogDown) / q11EdgeS002G038082P06LogDown)) + ((q11EdgeS002G038082P06LogK : Rat) * L2.hi)) = N3.frac (1330229541153684913501614817279349934971335741877899999997618264043857213279169511682362504063233326126635874427729005483417886987155162161717983182403055673290887343777538273) (1973726080647677060483442533534695296711899914701855509316060947536585305913318959657705593437687258068096690681847595092215103250408155539902036349812736000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (5921178241943031181450327600604085890135699744105566527948182842609755917739956878973116780313061774204290072045542785276645309751224466619706109049438208000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (741036389217 : Int) * 5921178241943031181450327600604085890135699744105566527948182842609755917739956878973116780313061774204290072045542785276645309751224466619706109049438208000000000000000000000 ≤ (3990688623455565181848618375246749682585585469042507748869315661838968130307289604361509046834163179374152673756527524733939418127901411097170354157229504968239566334880832861 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3065358182451524190771013149792102981240251955497757483690076242639551210646711548717048862263206963272440645271440161913263789963365659273683847364761625993154865980701147136 rfl
  have hInt115 : (3990688623455565181848618375246749682585585469042507748869315661838968130307289604361509046834163179374152673756527524733939418127901411097170354157229504968239566334880832861 : Int) * 1099511627776 < ((741036389217 : Int)+1) * 5921178241943031181450327600604085890135699744105566527948182842609755917739956878973116780313061774204290072045542785276645309751224466619706109049438208000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2855820059491506990679314450811982908895447788607809044258106599970204707093245330256067918049854810931849426774102623363381519787858807346022261684676582006845134019298852863 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS002G038082P06LogY * q11EdgeS002G038082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS002G038082P06LogY) * q11EdgeS002G038082P06LogP6) / ((1 : Rat) - (q11EdgeS002G038082P06LogY ^ 2))))) + ((q11EdgeS002G038082P06LogK : Rat) * L2.lo))) = N3.frac (741036389217) 1099511627776 := root129_rdn_cert (741036389217 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (1973726080647677060483442533534695296711899914701855509316060947536585305913318959657705593437687258068096690681847595092215103250408155539902036349812736000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((741036389219 : Int)-1) * 1973726080647677060483442533534695296711899914701855509316060947536585305913318959657705593437687258068096690681847595092215103250408155539902036349812736000000000000000000000 < (1330229541153684913501614817279349934971335741877899999997618264043857213279169511682362504063233326126635874427729005483417886987155162161717983182403055673290887343777538273 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1060004504795819226426377510219648649913200409597488324597909778857046944219082920327406843678769378298083005970452843233865885883454303425161826746934742104278011372369870847 rfl
  have hInt119 : (1330229541153684913501614817279349934971335741877899999997618264043857213279169511682362504063233326126635874427729005483417886987155162161717983182403055673290887343777538273 : Int) * 1099511627776 ≤ (741036389219 : Int) * 1973726080647677060483442533534695296711899914701855509316060947536585305913318959657705593437687258068096690681847595092215103250408155539902036349812736000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 913721575851857834057065023315046646798699505104367184718151168679538361694236039330298749758917879770013684711394751858349217366953852114740209602877993895721988627630129152 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS002G038082P06LogY * q11EdgeS002G038082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS002G038082P06LogY) * q11EdgeS002G038082P06LogP6) / ((1 : Rat) - (q11EdgeS002G038082P06LogY ^ 2))))) + ((q11EdgeS002G038082P06LogUp - q11EdgeS002G038082P06LogDown) / q11EdgeS002G038082P06LogDown)) + ((q11EdgeS002G038082P06LogK : Rat) * L2.hi))) = N3.frac (741036389219) 1099511627776 := root129_rup_cert (741036389219 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS002G038082P06LogPositive.lo = N3.frac (741036389217) (1099511627776) := rfl
  have hBridge122 : q11EdgeS002G038082P06LogPositive.hi = N3.frac (741036389219) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (741036389217 : Int) * 1099511627776 = (741036389217 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS002G038082P06LogY * q11EdgeS002G038082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS002G038082P06LogY) * q11EdgeS002G038082P06LogP6) / ((1 : Rat) - (q11EdgeS002G038082P06LogY ^ 2))))) + ((q11EdgeS002G038082P06LogK : Rat) * L2.lo))) = q11EdgeS002G038082P06LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (741036389219 : Int) * 1099511627776 = (741036389219 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS002G038082P06LogY * q11EdgeS002G038082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS002G038082P06LogY) * q11EdgeS002G038082P06LogP6) / ((1 : Rat) - (q11EdgeS002G038082P06LogY ^ 2))))) + ((q11EdgeS002G038082P06LogUp - q11EdgeS002G038082P06LogDown) / q11EdgeS002G038082P06LogDown)) + ((q11EdgeS002G038082P06LogK : Rat) * L2.hi))) = q11EdgeS002G038082P06LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS002G038082P06LogValue : QI := ⟨((741036389217 : Rat) / 1099511627776), ((741036389219 : Rat) / 1099511627776)⟩
theorem q11EdgeS002G038082P06LogValue_exact : logI q11EdgeS002G038082P06LogArgument = q11EdgeS002G038082P06LogValue := by
  refine q11LogI082_exact q11EdgeS002G038082P06LogArgument q11EdgeS002G038082P06LogK q11EdgeS002G038082P06LogPositive q11EdgeS002G038082P06LogValue q11EdgeS002G038082P06LogK_exact q11EdgeS002G038082P06LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G038082P06LogArgument = N3.frac (3116778565843872265177863437256925997094481) (1588565309224051698690396527212512025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1588565309224051698690396527212512025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1588565309224051698690396527212512024999999 rfl
  have hInt7 : (0 : Int) * 1588565309224051698690396527212512025000000 < (3116778565843872265177863437256925997094481 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3116778565843872265177863437256925997094480 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G038082P06LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G038082P06LogPositive.lo = N3.frac (741036389217) (1099511627776) := rfl
  have hBridge10 : q11EdgeS002G038082P06LogPositive.hi = N3.frac (741036389219) (1099511627776) := rfl
  have hBridge11 : q11EdgeS002G038082P06LogValue.lo = N3.frac (741036389217) (1099511627776) := rfl
  have hBridge12 : q11EdgeS002G038082P06LogValue.hi = N3.frac (741036389219) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (741036389217 : Int) * 1099511627776 = (741036389217 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS002G038082P06LogPositive.lo = q11EdgeS002G038082P06LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (741036389219 : Int) * 1099511627776 = (741036389219 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS002G038082P06LogPositive.hi = q11EdgeS002G038082P06LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G038082P06AtanMagnitude : Rat := ((1746057472243281580809 : Rat) / 260886698525000000000)
def q11EdgeS002G038082P06AtanReduced : Rat := ((260886698525000000000 : Rat) / 1746057472243281580809)
def q11EdgeS002G038082P06AtanRatio : Rat := ((-702510678143281580809 : Rat) / 7245116587498126323236)
def q11EdgeS002G038082P06AtanDown : Rat := ((-13326539503 : Rat) / 137438953472)
def q11EdgeS002G038082P06AtanUp : Rat := ((-106612316023 : Rat) / 1099511627776)
def q11EdgeS002G038082P06AtanIndex : Nat := 1
theorem q11EdgeS002G038082P06AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G038082P06AtanArgument = q11EdgeS002G038082P06AtanMagnitude := by
  have hBridge1 : q11EdgeS002G038082P06AtanArgument = N3.frac (1746057472243281580809) (260886698525000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (260886698525000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 260886698524999999999 rfl
  have hInt5 : (0 : Int) * 260886698525000000000 ≤ (1746057472243281580809 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1746057472243281580809 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G038082P06AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G038082P06AtanMagnitude = N3.frac (1746057472243281580809) (260886698525000000000) := rfl
  have hInt8 : (260886698525000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (260886698525000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1746057472243281580809 : Int) * 260886698525000000000 = (1746057472243281580809 : Int) * 260886698525000000000 := rfl
  have hBridge11 : q11EdgeS002G038082P06AtanArgument = q11EdgeS002G038082P06AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G038082P06AtanReduced_exact : q11AtanPArg082 q11EdgeS002G038082P06AtanMagnitude = q11EdgeS002G038082P06AtanReduced := by
  have hBridge1 : q11EdgeS002G038082P06AtanMagnitude = N3.frac (1746057472243281580809) (260886698525000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (260886698525000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 260886698524999999999 rfl
  have hInt5 : (1 : Int) * 260886698525000000000 < (1746057472243281580809 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1485170773718281580808 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G038082P06AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (260886698525000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1746057472243281580809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1746057472243281580809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 260886698525000000000 * (1746057472243281580809 : Int) = (260886698525000000000 : Int) * 1 * (1746057472243281580809 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G038082P06AtanMagnitude) = N3.frac (260886698525000000000) (1746057472243281580809) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G038082P06AtanReduced = N3.frac (260886698525000000000) (1746057472243281580809) := rfl
  have hInt14 : (1746057472243281580809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1746057472243281580809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (260886698525000000000 : Int) * 1746057472243281580809 = (260886698525000000000 : Int) * 1746057472243281580809 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G038082P06AtanMagnitude) = q11EdgeS002G038082P06AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G038082P06AtanIndex_exact : atIdx q11EdgeS002G038082P06AtanReduced = q11EdgeS002G038082P06AtanIndex := by
  have hBridge1 : q11EdgeS002G038082P06AtanReduced = N3.frac (260886698525000000000) (1746057472243281580809) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (1746057472243281580809 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1746057472243281580808 rfl
  have hInt12 : (1 : Int) * 1746057472243281580809 ≤ (260886698525000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 341036115956718419191 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS002G038082P06AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (1746057472243281580809 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1746057472243281580808 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (260886698525000000000 : Int) * 8 < (3 : Int) * 1746057472243281580809 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3151078828529844742426 rfl
  have hBridge25 : q11EdgeS002G038082P06AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS002G038082P06AtanIndex]
theorem q11EdgeS002G038082P06AtanRatio_exact : (q11EdgeS002G038082P06AtanReduced - (q11EdgeS002G038082P06AtanIndex : Rat) / 4) / (1 + q11EdgeS002G038082P06AtanReduced * ((q11EdgeS002G038082P06AtanIndex : Rat) / 4)) = q11EdgeS002G038082P06AtanRatio := by
  have hBridge1 : q11EdgeS002G038082P06AtanReduced = N3.frac (260886698525000000000) (1746057472243281580809) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS002G038082P06AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS002G038082P06AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS002G038082P06AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G038082P06AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (1746057472243281580809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (6984229888973126323236 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((260886698525000000000 : Int) * 4 - (1 : Int) * 1746057472243281580809) * (6984229888973126323236 : Int) = (-702510678143281580809 : Int) * 1746057472243281580809 * 4 := rfl
  have hBridge16 : (q11EdgeS002G038082P06AtanReduced - ((q11EdgeS002G038082P06AtanIndex : Rat) / (4 : Rat))) = N3.frac (-702510678143281580809) (6984229888973126323236) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (1746057472243281580809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1746057472243281580809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (260886698525000000000 : Int) * (1 : Int) * (1746057472243281580809 : Int) = (65221674631250000000 : Int) * 1746057472243281580809 * 4 := rfl
  have hBridge22 : (q11EdgeS002G038082P06AtanReduced * ((q11EdgeS002G038082P06AtanIndex : Rat) / (4 : Rat))) = N3.frac (65221674631250000000) (1746057472243281580809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1746057472243281580809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1746057472243281580809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1746057472243281580809 + (65221674631250000000 : Int) * 1) * (1746057472243281580809 : Int) = (1811279146874531580809 : Int) * 1 * 1746057472243281580809 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G038082P06AtanReduced * ((q11EdgeS002G038082P06AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1811279146874531580809) (1746057472243281580809) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (6984229888973126323236 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1746057472243281580809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (7245116587498126323236 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1811279146874531580809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-702510678143281580809 : Int) * 1746057472243281580809 * (7245116587498126323236 : Int) = (-702510678143281580809 : Int) * 6984229888973126323236 * (1811279146874531580809 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G038082P06AtanReduced - ((q11EdgeS002G038082P06AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G038082P06AtanReduced * ((q11EdgeS002G038082P06AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-702510678143281580809) (7245116587498126323236) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G038082P06AtanRatio = N3.frac (-702510678143281580809) (7245116587498126323236) := rfl
  have hInt35 : (7245116587498126323236 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (7245116587498126323236 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-702510678143281580809 : Int) * 7245116587498126323236 = (-702510678143281580809 : Int) * 7245116587498126323236 := rfl
  have hBridge38 : ((q11EdgeS002G038082P06AtanReduced - ((q11EdgeS002G038082P06AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G038082P06AtanReduced * ((q11EdgeS002G038082P06AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G038082P06AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G038082P06AtanDown_exact : rdn q11EdgeS002G038082P06AtanRatio = q11EdgeS002G038082P06AtanDown := by
  have hBridge1 : q11EdgeS002G038082P06AtanRatio = N3.frac (-702510678143281580809) (7245116587498126323236) := rfl
  have hInt2 : 0 < (7245116587498126323236 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-106612316024 : Int) * 7245116587498126323236 ≤ (-702510678143281580809 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1733534807087533382880 rfl
  have hInt4 : (-702510678143281580809 : Int) * 1099511627776 < ((-106612316024 : Int)+1) * 7245116587498126323236 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5511581780410592940355 rfl
  have hBridge5 : (rdn q11EdgeS002G038082P06AtanRatio) = N3.frac (-106612316024) 1099511627776 := root129_rdn_cert (-106612316024 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G038082P06AtanDown = N3.frac (-13326539503) (137438953472) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-106612316024 : Int) * 137438953472 = (-13326539503 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G038082P06AtanRatio) = q11EdgeS002G038082P06AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G038082P06AtanUp_exact : rup q11EdgeS002G038082P06AtanRatio = q11EdgeS002G038082P06AtanUp := by
  have hBridge1 : q11EdgeS002G038082P06AtanRatio = N3.frac (-702510678143281580809) (7245116587498126323236) := rfl
  have hInt2 : 0 < (7245116587498126323236 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-106612316023 : Int)-1) * 7245116587498126323236 < (-702510678143281580809 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1733534807087533382879 rfl
  have hInt4 : (-702510678143281580809 : Int) * 1099511627776 ≤ (-106612316023 : Int) * 7245116587498126323236 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5511581780410592940356 rfl
  have hBridge5 : (rup q11EdgeS002G038082P06AtanRatio) = N3.frac (-106612316023) 1099511627776 := root129_rup_cert (-106612316023 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G038082P06AtanUp = N3.frac (-106612316023) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-106612316023 : Int) * 1099511627776 = (-106612316023 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G038082P06AtanRatio) = q11EdgeS002G038082P06AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G038082P06AtanH0 : Rat := ((8307035860493270185127247984212787801223693057458134497618922060640162925691134882310831433422732850561193350509797 : Rat) / (3465 * 2 ^ 370))
def q11EdgeS002G038082P06AtanH1 : Rat := ((146224544506499872977698746102344705166609483857637213280528296664145387209315345365173291707 : Rat) / (3465 * 2 ^ 296))
def q11EdgeS002G038082P06AtanH2 : Rat := ((4639670913654269542909138225999625160623916966876816946202850071218597 : Rat) / (3465 * 2 ^ 222))
def q11EdgeS002G038082P06AtanH3 : Rat := ((35068055091080234847296115081880145538148660735 : Rat) / (693 * 2 ^ 148))
def q11EdgeS002G038082P06AtanH4 : Rat := ((206185755350139214019543 : Rat) / (99 * 2 ^ 74))
def q11EdgeS002G038082P06AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G038082P06AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G038082P06AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G038082P06AtanP1 : Rat := ((177596655125019487009 : Rat) / (1 * 2 ^ 74))
def q11EdgeS002G038082P06AtanP2 : Rat := ((31540571911595110420858581921993519766081 : Rat) / (1 * 2 ^ 148))
def q11EdgeS002G038082P06AtanP3 : Rat := ((5601500072229433445458221581117970047355199154832748298341729 : Rat) / (1 * 2 ^ 222))
def q11EdgeS002G038082P06AtanP4 : Rat := ((994807676510502437969505311357256883813296462788897617788653672768795644958098561 : Rat) / (1 * 2 ^ 296))
def q11EdgeS002G038082P06AtanP5 : Rat := ((176674515840957650742687369297573730152350173458412427567835626873762330073444503789328234396281094049 : Rat) / (1 * 2 ^ 370))
def q11EdgeS002G038082P06AtanP6 : Rat := ((31376803059186348106559512225143356858576435606885242847980282012689476706241349108690084283207839215785577290371262709441 : Rat) / (1 * 2 ^ 444))
theorem q11EdgeS002G038082P06AtanH6_exact : hsum (-q11EdgeS002G038082P06AtanDown ^ 2) 6 0 = q11EdgeS002G038082P06AtanH6 := by
  have hBridge1 : q11EdgeS002G038082P06AtanDown = N3.frac (-13326539503) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-13326539503 : Int) * (-13326539503 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (177596655125019487009 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS002G038082P06AtanDown * q11EdgeS002G038082P06AtanDown) = N3.frac (177596655125019487009) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G038082P06AtanDown ^ 2) = (q11EdgeS002G038082P06AtanDown * q11EdgeS002G038082P06AtanDown) := pow_two q11EdgeS002G038082P06AtanDown
  have hBridge8 : (q11EdgeS002G038082P06AtanDown ^ 2) = N3.frac (177596655125019487009) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G038082P06AtanDown ^ 2)) = N3.frac (-177596655125019487009) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (177596655125019487009) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G038082P06AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G038082P06AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G038082P06AtanH5_exact : hsum (-q11EdgeS002G038082P06AtanDown ^ 2) 5 1 = q11EdgeS002G038082P06AtanH5 := by
  have hBridge1 : q11EdgeS002G038082P06AtanDown = N3.frac (-13326539503) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-13326539503 : Int) * (-13326539503 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (177596655125019487009 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS002G038082P06AtanDown * q11EdgeS002G038082P06AtanDown) = N3.frac (177596655125019487009) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G038082P06AtanDown ^ 2) = (q11EdgeS002G038082P06AtanDown * q11EdgeS002G038082P06AtanDown) := pow_two q11EdgeS002G038082P06AtanDown
  have hBridge8 : (q11EdgeS002G038082P06AtanDown ^ 2) = N3.frac (177596655125019487009) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G038082P06AtanDown ^ 2)) = N3.frac (-177596655125019487009) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (177596655125019487009) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G038082P06AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G038082P06AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-177596655125019487009 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G038082P06AtanDown ^ 2)) * q11EdgeS002G038082P06AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G038082P06AtanDown ^ 2)) * q11EdgeS002G038082P06AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G038082P06AtanDown ^ 2)) * q11EdgeS002G038082P06AtanH6)) = q11EdgeS002G038082P06AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G038082P06AtanDown ^ 2) 5 0 q11EdgeS002G038082P06AtanH6 q11EdgeS002G038082P06AtanH5 q11EdgeS002G038082P06AtanH6_exact hBridge33
private theorem root158SharedFracBridge_44e60c5d80e5fd35 : q11EdgeS002G038082P06AtanH4 = N3.frac (206185755350139214019543) (((99 * 2 ^ 74 : Nat) : Int)) := by simp only [q11EdgeS002G038082P06AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G038082P06AtanH4_exact : hsum (-q11EdgeS002G038082P06AtanDown ^ 2) 4 2 = q11EdgeS002G038082P06AtanH4 := by
  have hBridge1 : q11EdgeS002G038082P06AtanDown = N3.frac (-13326539503) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-13326539503 : Int) * (-13326539503 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (177596655125019487009 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS002G038082P06AtanDown * q11EdgeS002G038082P06AtanDown) = N3.frac (177596655125019487009) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G038082P06AtanDown ^ 2) = (q11EdgeS002G038082P06AtanDown * q11EdgeS002G038082P06AtanDown) := pow_two q11EdgeS002G038082P06AtanDown
  have hBridge8 : (q11EdgeS002G038082P06AtanDown ^ 2) = N3.frac (177596655125019487009) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G038082P06AtanDown ^ 2)) = N3.frac (-177596655125019487009) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (177596655125019487009) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G038082P06AtanH4 = N3.frac (206185755350139214019543) (((99 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_44e60c5d80e5fd35
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G038082P06AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-177596655125019487009 : Int) * (1 : Int) * (((11 * 2 ^ 74 : Nat) : Int) : Int) = (-177596655125019487009 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G038082P06AtanDown ^ 2)) * q11EdgeS002G038082P06AtanH5) = N3.frac (-177596655125019487009) (((11 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 74 : Nat) : Int) + (-177596655125019487009 : Int) * 9) * (((99 * 2 ^ 74 : Nat) : Int) : Int) = (206185755350139214019543 : Int) * 9 * ((11 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G038082P06AtanDown ^ 2)) * q11EdgeS002G038082P06AtanH5)) = N3.frac (206185755350139214019543) (((99 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (206185755350139214019543 : Int) * ((99 * 2 ^ 74 : Nat) : Int) = (206185755350139214019543 : Int) * ((99 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G038082P06AtanDown ^ 2)) * q11EdgeS002G038082P06AtanH5)) = q11EdgeS002G038082P06AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G038082P06AtanDown ^ 2) 4 1 q11EdgeS002G038082P06AtanH5 q11EdgeS002G038082P06AtanH4 q11EdgeS002G038082P06AtanH5_exact hBridge33
private theorem root158SharedFracBridge_aa446f837b67c997 : q11EdgeS002G038082P06AtanH3 = N3.frac (35068055091080234847296115081880145538148660735) (((693 * 2 ^ 148 : Nat) : Int)) := by simp only [q11EdgeS002G038082P06AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G038082P06AtanH3_exact : hsum (-q11EdgeS002G038082P06AtanDown ^ 2) 3 3 = q11EdgeS002G038082P06AtanH3 := by
  have hBridge1 : q11EdgeS002G038082P06AtanDown = N3.frac (-13326539503) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-13326539503 : Int) * (-13326539503 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (177596655125019487009 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS002G038082P06AtanDown * q11EdgeS002G038082P06AtanDown) = N3.frac (177596655125019487009) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G038082P06AtanDown ^ 2) = (q11EdgeS002G038082P06AtanDown * q11EdgeS002G038082P06AtanDown) := pow_two q11EdgeS002G038082P06AtanDown
  have hBridge8 : (q11EdgeS002G038082P06AtanDown ^ 2) = N3.frac (177596655125019487009) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G038082P06AtanDown ^ 2)) = N3.frac (-177596655125019487009) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (177596655125019487009) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G038082P06AtanH3 = N3.frac (35068055091080234847296115081880145538148660735) (((693 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_aa446f837b67c997
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G038082P06AtanH4 = N3.frac (206185755350139214019543) (((99 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_44e60c5d80e5fd35
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-177596655125019487009 : Int) * (206185755350139214019543 : Int) * (((99 * 2 ^ 148 : Nat) : Int) : Int) = (-36617900484610315556637523142122726760616887 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((99 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G038082P06AtanDown ^ 2)) * q11EdgeS002G038082P06AtanH4) = N3.frac (-36617900484610315556637523142122726760616887) (((99 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 148 : Nat) : Int) + (-36617900484610315556637523142122726760616887 : Int) * 7) * (((693 * 2 ^ 148 : Nat) : Int) : Int) = (35068055091080234847296115081880145538148660735 : Int) * 7 * ((99 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G038082P06AtanDown ^ 2)) * q11EdgeS002G038082P06AtanH4)) = N3.frac (35068055091080234847296115081880145538148660735) (((693 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (35068055091080234847296115081880145538148660735 : Int) * ((693 * 2 ^ 148 : Nat) : Int) = (35068055091080234847296115081880145538148660735 : Int) * ((693 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G038082P06AtanDown ^ 2)) * q11EdgeS002G038082P06AtanH4)) = q11EdgeS002G038082P06AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G038082P06AtanDown ^ 2) 3 2 q11EdgeS002G038082P06AtanH4 q11EdgeS002G038082P06AtanH3 q11EdgeS002G038082P06AtanH4_exact hBridge33
private theorem root158SharedFracBridge_947cc735cee57d6f : q11EdgeS002G038082P06AtanH2 = N3.frac (4639670913654269542909138225999625160623916966876816946202850071218597) (((3465 * 2 ^ 222 : Nat) : Int)) := by simp only [q11EdgeS002G038082P06AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G038082P06AtanH2_exact : hsum (-q11EdgeS002G038082P06AtanDown ^ 2) 2 4 = q11EdgeS002G038082P06AtanH2 := by
  have hBridge1 : q11EdgeS002G038082P06AtanDown = N3.frac (-13326539503) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-13326539503 : Int) * (-13326539503 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (177596655125019487009 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS002G038082P06AtanDown * q11EdgeS002G038082P06AtanDown) = N3.frac (177596655125019487009) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G038082P06AtanDown ^ 2) = (q11EdgeS002G038082P06AtanDown * q11EdgeS002G038082P06AtanDown) := pow_two q11EdgeS002G038082P06AtanDown
  have hBridge8 : (q11EdgeS002G038082P06AtanDown ^ 2) = N3.frac (177596655125019487009) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G038082P06AtanDown ^ 2)) = N3.frac (-177596655125019487009) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (177596655125019487009) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G038082P06AtanH2 = N3.frac (4639670913654269542909138225999625160623916966876816946202850071218597) (((3465 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_947cc735cee57d6f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G038082P06AtanH3 = N3.frac (35068055091080234847296115081880145538148660735) (((693 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_aa446f837b67c997
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-177596655125019487009 : Int) * (35068055091080234847296115081880145538148660735 : Int) * (((693 * 2 ^ 222 : Nat) : Int) : Int) = (-6227969285915760303384427565305170716743660865667447229670080891615 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((693 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G038082P06AtanDown ^ 2)) * q11EdgeS002G038082P06AtanH3) = N3.frac (-6227969285915760303384427565305170716743660865667447229670080891615) (((693 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 222 : Nat) : Int) + (-6227969285915760303384427565305170716743660865667447229670080891615 : Int) * 5) * (((3465 * 2 ^ 222 : Nat) : Int) : Int) = (4639670913654269542909138225999625160623916966876816946202850071218597 : Int) * 5 * ((693 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G038082P06AtanDown ^ 2)) * q11EdgeS002G038082P06AtanH3)) = N3.frac (4639670913654269542909138225999625160623916966876816946202850071218597) (((3465 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (4639670913654269542909138225999625160623916966876816946202850071218597 : Int) * ((3465 * 2 ^ 222 : Nat) : Int) = (4639670913654269542909138225999625160623916966876816946202850071218597 : Int) * ((3465 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G038082P06AtanDown ^ 2)) * q11EdgeS002G038082P06AtanH3)) = q11EdgeS002G038082P06AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G038082P06AtanDown ^ 2) 2 3 q11EdgeS002G038082P06AtanH3 q11EdgeS002G038082P06AtanH2 q11EdgeS002G038082P06AtanH3_exact hBridge33
private theorem root158SharedFracBridge_06a001cf7ead84bf : q11EdgeS002G038082P06AtanH1 = N3.frac (146224544506499872977698746102344705166609483857637213280528296664145387209315345365173291707) (((3465 * 2 ^ 296 : Nat) : Int)) := by simp only [q11EdgeS002G038082P06AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G038082P06AtanH1_exact : hsum (-q11EdgeS002G038082P06AtanDown ^ 2) 1 5 = q11EdgeS002G038082P06AtanH1 := by
  have hBridge1 : q11EdgeS002G038082P06AtanDown = N3.frac (-13326539503) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-13326539503 : Int) * (-13326539503 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (177596655125019487009 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS002G038082P06AtanDown * q11EdgeS002G038082P06AtanDown) = N3.frac (177596655125019487009) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G038082P06AtanDown ^ 2) = (q11EdgeS002G038082P06AtanDown * q11EdgeS002G038082P06AtanDown) := pow_two q11EdgeS002G038082P06AtanDown
  have hBridge8 : (q11EdgeS002G038082P06AtanDown ^ 2) = N3.frac (177596655125019487009) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G038082P06AtanDown ^ 2)) = N3.frac (-177596655125019487009) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (177596655125019487009) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G038082P06AtanH1 = N3.frac (146224544506499872977698746102344705166609483857637213280528296664145387209315345365173291707) (((3465 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_06a001cf7ead84bf
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G038082P06AtanH2 = N3.frac (4639670913654269542909138225999625160623916966876816946202850071218597) (((3465 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_947cc735cee57d6f
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-177596655125019487009 : Int) * (4639670913654269542909138225999625160623916966876816946202850071218597 : Int) * (((3465 * 2 ^ 296 : Nat) : Int) : Int) = (-823990035145841374804677029707280834293390810122559812268092023624012867350523112440706373 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((3465 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G038082P06AtanDown ^ 2)) * q11EdgeS002G038082P06AtanH2) = N3.frac (-823990035145841374804677029707280834293390810122559812268092023624012867350523112440706373) (((3465 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 296 : Nat) : Int) + (-823990035145841374804677029707280834293390810122559812268092023624012867350523112440706373 : Int) * 3) * (((3465 * 2 ^ 296 : Nat) : Int) : Int) = (146224544506499872977698746102344705166609483857637213280528296664145387209315345365173291707 : Int) * 3 * ((3465 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G038082P06AtanDown ^ 2)) * q11EdgeS002G038082P06AtanH2)) = N3.frac (146224544506499872977698746102344705166609483857637213280528296664145387209315345365173291707) (((3465 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (146224544506499872977698746102344705166609483857637213280528296664145387209315345365173291707 : Int) * ((3465 * 2 ^ 296 : Nat) : Int) = (146224544506499872977698746102344705166609483857637213280528296664145387209315345365173291707 : Int) * ((3465 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G038082P06AtanDown ^ 2)) * q11EdgeS002G038082P06AtanH2)) = q11EdgeS002G038082P06AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G038082P06AtanDown ^ 2) 1 4 q11EdgeS002G038082P06AtanH2 q11EdgeS002G038082P06AtanH1 q11EdgeS002G038082P06AtanH2_exact hBridge33
private theorem root158SharedFracBridge_4a962f5cce3db57b : q11EdgeS002G038082P06AtanH0 = N3.frac (8307035860493270185127247984212787801223693057458134497618922060640162925691134882310831433422732850561193350509797) (((3465 * 2 ^ 370 : Nat) : Int)) := by simp only [q11EdgeS002G038082P06AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G038082P06AtanH0_exact : hsum (-q11EdgeS002G038082P06AtanDown ^ 2) 0 6 = q11EdgeS002G038082P06AtanH0 := by
  have hBridge1 : q11EdgeS002G038082P06AtanDown = N3.frac (-13326539503) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-13326539503 : Int) * (-13326539503 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (177596655125019487009 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS002G038082P06AtanDown * q11EdgeS002G038082P06AtanDown) = N3.frac (177596655125019487009) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G038082P06AtanDown ^ 2) = (q11EdgeS002G038082P06AtanDown * q11EdgeS002G038082P06AtanDown) := pow_two q11EdgeS002G038082P06AtanDown
  have hBridge8 : (q11EdgeS002G038082P06AtanDown ^ 2) = N3.frac (177596655125019487009) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G038082P06AtanDown ^ 2)) = N3.frac (-177596655125019487009) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (177596655125019487009) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G038082P06AtanH0 = N3.frac (8307035860493270185127247984212787801223693057458134497618922060640162925691134882310831433422732850561193350509797) (((3465 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_4a962f5cce3db57b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G038082P06AtanH1 = N3.frac (146224544506499872977698746102344705166609483857637213280528296664145387209315345365173291707) (((3465 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_06a001cf7ead84bf
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-177596655125019487009 : Int) * (146224544506499872977698746102344705166609483857637213280528296664145387209315345365173291707 : Int) * (((3465 * 2 ^ 370 : Nat) : Int) : Int) = (-25968990001533920741091490091266265829608735276409734829859472911559848859514212449326804686168070788597053934363 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((3465 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G038082P06AtanDown ^ 2)) * q11EdgeS002G038082P06AtanH1) = N3.frac (-25968990001533920741091490091266265829608735276409734829859472911559848859514212449326804686168070788597053934363) (((3465 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 370 : Nat) : Int) + (-25968990001533920741091490091266265829608735276409734829859472911559848859514212449326804686168070788597053934363 : Int) * 1) * (((3465 * 2 ^ 370 : Nat) : Int) : Int) = (8307035860493270185127247984212787801223693057458134497618922060640162925691134882310831433422732850561193350509797 : Int) * 1 * ((3465 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G038082P06AtanDown ^ 2)) * q11EdgeS002G038082P06AtanH1)) = N3.frac (8307035860493270185127247984212787801223693057458134497618922060640162925691134882310831433422732850561193350509797) (((3465 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8307035860493270185127247984212787801223693057458134497618922060640162925691134882310831433422732850561193350509797 : Int) * ((3465 * 2 ^ 370 : Nat) : Int) = (8307035860493270185127247984212787801223693057458134497618922060640162925691134882310831433422732850561193350509797 : Int) * ((3465 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G038082P06AtanDown ^ 2)) * q11EdgeS002G038082P06AtanH1)) = q11EdgeS002G038082P06AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G038082P06AtanDown ^ 2) 0 5 q11EdgeS002G038082P06AtanH1 q11EdgeS002G038082P06AtanH0 q11EdgeS002G038082P06AtanH1_exact hBridge33
theorem q11EdgeS002G038082P06AtanP0_exact : (q11EdgeS002G038082P06AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G038082P06AtanP0 := by
  have hBridge1 : q11EdgeS002G038082P06AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G038082P06AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_cd347565f0005a54 : q11EdgeS002G038082P06AtanP1 = N3.frac (177596655125019487009) (((1 * 2 ^ 74 : Nat) : Int)) := by simp only [q11EdgeS002G038082P06AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G038082P06AtanP1_exact : (q11EdgeS002G038082P06AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G038082P06AtanP1 := by
  have hBridge1 : q11EdgeS002G038082P06AtanP1 = N3.frac (177596655125019487009) (((1 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_cd347565f0005a54
  have hBridge2 : q11EdgeS002G038082P06AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G038082P06AtanDown = N3.frac (-13326539503) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-13326539503 : Int) * (-13326539503 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (177596655125019487009 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS002G038082P06AtanDown * q11EdgeS002G038082P06AtanDown) = N3.frac (177596655125019487009) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G038082P06AtanDown ^ 2) = (q11EdgeS002G038082P06AtanDown * q11EdgeS002G038082P06AtanDown) := pow_two q11EdgeS002G038082P06AtanDown
  have hBridge10 : (q11EdgeS002G038082P06AtanDown ^ 2) = N3.frac (177596655125019487009) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (177596655125019487009 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (177596655125019487009 : Int) * 1 * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G038082P06AtanP0 * (q11EdgeS002G038082P06AtanDown ^ 2)) = N3.frac (177596655125019487009) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (177596655125019487009 : Int) * ((1 * 2 ^ 74 : Nat) : Int) = (177596655125019487009 : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G038082P06AtanP0 * (q11EdgeS002G038082P06AtanDown ^ 2)) = q11EdgeS002G038082P06AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G038082P06AtanDown ^ 2) 0 q11EdgeS002G038082P06AtanP0 q11EdgeS002G038082P06AtanP1 q11EdgeS002G038082P06AtanP0_exact hBridge19
private theorem root158SharedFracBridge_d81517f37efd58fc : q11EdgeS002G038082P06AtanP2 = N3.frac (31540571911595110420858581921993519766081) (((1 * 2 ^ 148 : Nat) : Int)) := by simp only [q11EdgeS002G038082P06AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G038082P06AtanP2_exact : (q11EdgeS002G038082P06AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G038082P06AtanP2 := by
  have hBridge1 : q11EdgeS002G038082P06AtanP2 = N3.frac (31540571911595110420858581921993519766081) (((1 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_d81517f37efd58fc
  have hBridge2 : q11EdgeS002G038082P06AtanP1 = N3.frac (177596655125019487009) (((1 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_cd347565f0005a54
  have hBridge3 : q11EdgeS002G038082P06AtanDown = N3.frac (-13326539503) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-13326539503 : Int) * (-13326539503 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (177596655125019487009 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS002G038082P06AtanDown * q11EdgeS002G038082P06AtanDown) = N3.frac (177596655125019487009) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G038082P06AtanDown ^ 2) = (q11EdgeS002G038082P06AtanDown * q11EdgeS002G038082P06AtanDown) := pow_two q11EdgeS002G038082P06AtanDown
  have hBridge10 : (q11EdgeS002G038082P06AtanDown ^ 2) = N3.frac (177596655125019487009) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (177596655125019487009 : Int) * (177596655125019487009 : Int) * (((1 * 2 ^ 148 : Nat) : Int) : Int) = (31540571911595110420858581921993519766081 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G038082P06AtanP1 * (q11EdgeS002G038082P06AtanDown ^ 2)) = N3.frac (31540571911595110420858581921993519766081) (((1 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (31540571911595110420858581921993519766081 : Int) * ((1 * 2 ^ 148 : Nat) : Int) = (31540571911595110420858581921993519766081 : Int) * ((1 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G038082P06AtanP1 * (q11EdgeS002G038082P06AtanDown ^ 2)) = q11EdgeS002G038082P06AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G038082P06AtanDown ^ 2) 1 q11EdgeS002G038082P06AtanP1 q11EdgeS002G038082P06AtanP2 q11EdgeS002G038082P06AtanP1_exact hBridge19
private theorem root158SharedFracBridge_2be4d506522ffd21 : q11EdgeS002G038082P06AtanP3 = N3.frac (5601500072229433445458221581117970047355199154832748298341729) (((1 * 2 ^ 222 : Nat) : Int)) := by simp only [q11EdgeS002G038082P06AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G038082P06AtanP3_exact : (q11EdgeS002G038082P06AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G038082P06AtanP3 := by
  have hBridge1 : q11EdgeS002G038082P06AtanP3 = N3.frac (5601500072229433445458221581117970047355199154832748298341729) (((1 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_2be4d506522ffd21
  have hBridge2 : q11EdgeS002G038082P06AtanP2 = N3.frac (31540571911595110420858581921993519766081) (((1 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_d81517f37efd58fc
  have hBridge3 : q11EdgeS002G038082P06AtanDown = N3.frac (-13326539503) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-13326539503 : Int) * (-13326539503 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (177596655125019487009 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS002G038082P06AtanDown * q11EdgeS002G038082P06AtanDown) = N3.frac (177596655125019487009) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G038082P06AtanDown ^ 2) = (q11EdgeS002G038082P06AtanDown * q11EdgeS002G038082P06AtanDown) := pow_two q11EdgeS002G038082P06AtanDown
  have hBridge10 : (q11EdgeS002G038082P06AtanDown ^ 2) = N3.frac (177596655125019487009) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (31540571911595110420858581921993519766081 : Int) * (177596655125019487009 : Int) * (((1 * 2 ^ 222 : Nat) : Int) : Int) = (5601500072229433445458221581117970047355199154832748298341729 : Int) * ((1 * 2 ^ 148 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G038082P06AtanP2 * (q11EdgeS002G038082P06AtanDown ^ 2)) = N3.frac (5601500072229433445458221581117970047355199154832748298341729) (((1 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5601500072229433445458221581117970047355199154832748298341729 : Int) * ((1 * 2 ^ 222 : Nat) : Int) = (5601500072229433445458221581117970047355199154832748298341729 : Int) * ((1 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G038082P06AtanP2 * (q11EdgeS002G038082P06AtanDown ^ 2)) = q11EdgeS002G038082P06AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G038082P06AtanDown ^ 2) 2 q11EdgeS002G038082P06AtanP2 q11EdgeS002G038082P06AtanP3 q11EdgeS002G038082P06AtanP2_exact hBridge19
private theorem root158SharedFracBridge_30d47046af8008d0 : q11EdgeS002G038082P06AtanP4 = N3.frac (994807676510502437969505311357256883813296462788897617788653672768795644958098561) (((1 * 2 ^ 296 : Nat) : Int)) := by simp only [q11EdgeS002G038082P06AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G038082P06AtanP4_exact : (q11EdgeS002G038082P06AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G038082P06AtanP4 := by
  have hBridge1 : q11EdgeS002G038082P06AtanP4 = N3.frac (994807676510502437969505311357256883813296462788897617788653672768795644958098561) (((1 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_30d47046af8008d0
  have hBridge2 : q11EdgeS002G038082P06AtanP3 = N3.frac (5601500072229433445458221581117970047355199154832748298341729) (((1 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_2be4d506522ffd21
  have hBridge3 : q11EdgeS002G038082P06AtanDown = N3.frac (-13326539503) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-13326539503 : Int) * (-13326539503 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (177596655125019487009 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS002G038082P06AtanDown * q11EdgeS002G038082P06AtanDown) = N3.frac (177596655125019487009) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G038082P06AtanDown ^ 2) = (q11EdgeS002G038082P06AtanDown * q11EdgeS002G038082P06AtanDown) := pow_two q11EdgeS002G038082P06AtanDown
  have hBridge10 : (q11EdgeS002G038082P06AtanDown ^ 2) = N3.frac (177596655125019487009) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (5601500072229433445458221581117970047355199154832748298341729 : Int) * (177596655125019487009 : Int) * (((1 * 2 ^ 296 : Nat) : Int) : Int) = (994807676510502437969505311357256883813296462788897617788653672768795644958098561 : Int) * ((1 * 2 ^ 222 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G038082P06AtanP3 * (q11EdgeS002G038082P06AtanDown ^ 2)) = N3.frac (994807676510502437969505311357256883813296462788897617788653672768795644958098561) (((1 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (994807676510502437969505311357256883813296462788897617788653672768795644958098561 : Int) * ((1 * 2 ^ 296 : Nat) : Int) = (994807676510502437969505311357256883813296462788897617788653672768795644958098561 : Int) * ((1 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G038082P06AtanP3 * (q11EdgeS002G038082P06AtanDown ^ 2)) = q11EdgeS002G038082P06AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G038082P06AtanDown ^ 2) 3 q11EdgeS002G038082P06AtanP3 q11EdgeS002G038082P06AtanP4 q11EdgeS002G038082P06AtanP3_exact hBridge19
private theorem root158SharedFracBridge_aed62aa43fa9a9b8 : q11EdgeS002G038082P06AtanP5 = N3.frac (176674515840957650742687369297573730152350173458412427567835626873762330073444503789328234396281094049) (((1 * 2 ^ 370 : Nat) : Int)) := by simp only [q11EdgeS002G038082P06AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G038082P06AtanP5_exact : (q11EdgeS002G038082P06AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G038082P06AtanP5 := by
  have hBridge1 : q11EdgeS002G038082P06AtanP5 = N3.frac (176674515840957650742687369297573730152350173458412427567835626873762330073444503789328234396281094049) (((1 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_aed62aa43fa9a9b8
  have hBridge2 : q11EdgeS002G038082P06AtanP4 = N3.frac (994807676510502437969505311357256883813296462788897617788653672768795644958098561) (((1 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_30d47046af8008d0
  have hBridge3 : q11EdgeS002G038082P06AtanDown = N3.frac (-13326539503) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-13326539503 : Int) * (-13326539503 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (177596655125019487009 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS002G038082P06AtanDown * q11EdgeS002G038082P06AtanDown) = N3.frac (177596655125019487009) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G038082P06AtanDown ^ 2) = (q11EdgeS002G038082P06AtanDown * q11EdgeS002G038082P06AtanDown) := pow_two q11EdgeS002G038082P06AtanDown
  have hBridge10 : (q11EdgeS002G038082P06AtanDown ^ 2) = N3.frac (177596655125019487009) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (994807676510502437969505311357256883813296462788897617788653672768795644958098561 : Int) * (177596655125019487009 : Int) * (((1 * 2 ^ 370 : Nat) : Int) : Int) = (176674515840957650742687369297573730152350173458412427567835626873762330073444503789328234396281094049 : Int) * ((1 * 2 ^ 296 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G038082P06AtanP4 * (q11EdgeS002G038082P06AtanDown ^ 2)) = N3.frac (176674515840957650742687369297573730152350173458412427567835626873762330073444503789328234396281094049) (((1 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (176674515840957650742687369297573730152350173458412427567835626873762330073444503789328234396281094049 : Int) * ((1 * 2 ^ 370 : Nat) : Int) = (176674515840957650742687369297573730152350173458412427567835626873762330073444503789328234396281094049 : Int) * ((1 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G038082P06AtanP4 * (q11EdgeS002G038082P06AtanDown ^ 2)) = q11EdgeS002G038082P06AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G038082P06AtanDown ^ 2) 4 q11EdgeS002G038082P06AtanP4 q11EdgeS002G038082P06AtanP5 q11EdgeS002G038082P06AtanP4_exact hBridge19
private theorem root158SharedFracBridge_c4939b0d4d78f836 : q11EdgeS002G038082P06AtanP6 = N3.frac (31376803059186348106559512225143356858576435606885242847980282012689476706241349108690084283207839215785577290371262709441) (((1 * 2 ^ 444 : Nat) : Int)) := by simp only [q11EdgeS002G038082P06AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G038082P06AtanP6_exact : (q11EdgeS002G038082P06AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G038082P06AtanP6 := by
  have hBridge1 : q11EdgeS002G038082P06AtanP6 = N3.frac (31376803059186348106559512225143356858576435606885242847980282012689476706241349108690084283207839215785577290371262709441) (((1 * 2 ^ 444 : Nat) : Int)) := root158SharedFracBridge_c4939b0d4d78f836
  have hBridge2 : q11EdgeS002G038082P06AtanP5 = N3.frac (176674515840957650742687369297573730152350173458412427567835626873762330073444503789328234396281094049) (((1 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_aed62aa43fa9a9b8
  have hBridge3 : q11EdgeS002G038082P06AtanDown = N3.frac (-13326539503) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-13326539503 : Int) * (-13326539503 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (177596655125019487009 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS002G038082P06AtanDown * q11EdgeS002G038082P06AtanDown) = N3.frac (177596655125019487009) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G038082P06AtanDown ^ 2) = (q11EdgeS002G038082P06AtanDown * q11EdgeS002G038082P06AtanDown) := pow_two q11EdgeS002G038082P06AtanDown
  have hBridge10 : (q11EdgeS002G038082P06AtanDown ^ 2) = N3.frac (177596655125019487009) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (176674515840957650742687369297573730152350173458412427567835626873762330073444503789328234396281094049 : Int) * (177596655125019487009 : Int) * (((1 * 2 ^ 444 : Nat) : Int) : Int) = (31376803059186348106559512225143356858576435606885242847980282012689476706241349108690084283207839215785577290371262709441 : Int) * ((1 * 2 ^ 370 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G038082P06AtanP5 * (q11EdgeS002G038082P06AtanDown ^ 2)) = N3.frac (31376803059186348106559512225143356858576435606885242847980282012689476706241349108690084283207839215785577290371262709441) (((1 * 2 ^ 444 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (31376803059186348106559512225143356858576435606885242847980282012689476706241349108690084283207839215785577290371262709441 : Int) * ((1 * 2 ^ 444 : Nat) : Int) = (31376803059186348106559512225143356858576435606885242847980282012689476706241349108690084283207839215785577290371262709441 : Int) * ((1 * 2 ^ 444 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G038082P06AtanP5 * (q11EdgeS002G038082P06AtanDown ^ 2)) = q11EdgeS002G038082P06AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G038082P06AtanDown ^ 2) 5 q11EdgeS002G038082P06AtanP5 q11EdgeS002G038082P06AtanP6 q11EdgeS002G038082P06AtanP5_exact hBridge19
def q11EdgeS002G038082P06AtanSeries : QI := ⟨((-27184822876801224711177134520267550693373929653833104093458506775599282447104224051394189905071688040585802927642383950133790754693519109394694089767 : Rat) / (45045 * 2 ^ 481)), ((-27184822876542542203584208588573838299581987157411447405716526447440525930414221304623011084192650257593901805468952638031606697685729933609242776537 : Rat) / (45045 * 2 ^ 481))⟩
def q11EdgeS002G038082P06AtanShifted : QI := ⟨((3978020331067935194442473583286243855963379514644187032028110470851009561161919278884459971555376461133699696225187399002144893024134862372776361279732010678350473 : Rat) / (4295825958251953125 * 2 ^ 481)), ((3978020331092605080855609358422204232134708887554285049979290236695748618574239000846099213801964515068290786982882720606469393437766704137107523683591546205244791 : Rat) / (4295825958251953125 * 2 ^ 481))⟩
def q11EdgeS002G038082P06AtanPositive : QI := ⟨((38152271688300371518287700487445927250084892595260632345260941047042022016377758002905878590874984050336958506703060936013149194172348824753755122499158165498491529 : Rat) / (4295825958251953125 * 2 ^ 481)), ((38152271688325041404834941147157716054584339383804917275979956051664249425126033082654006242140218671004260615462784718922037602316430115416712091772976140672699767 : Rat) / (4295825958251953125 * 2 ^ 481))⟩
def q11EdgeS002G038082P06AtanValue : QI := ⟨((391008001685 : Rat) / 274877906944), ((782016003371 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_a4d1f986301fb84f : q11EdgeS002G038082P06AtanSeries.lo = N3.frac (-27184822876801224711177134520267550693373929653833104093458506775599282447104224051394189905071688040585802927642383950133790754693519109394694089767) (((45045 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS002G038082P06AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_d2c5d309052bf711 : q11EdgeS002G038082P06AtanSeries.hi = N3.frac (-27184822876542542203584208588573838299581987157411447405716526447440525930414221304623011084192650257593901805468952638031606697685729933609242776537) (((45045 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS002G038082P06AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G038082P06AtanSeries_exact : atser q11EdgeS002G038082P06AtanRatio = q11EdgeS002G038082P06AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G038082P06AtanRatio q11EdgeS002G038082P06AtanDown q11EdgeS002G038082P06AtanUp q11EdgeS002G038082P06AtanH0 q11EdgeS002G038082P06AtanP6 q11EdgeS002G038082P06AtanSeries
    q11EdgeS002G038082P06AtanDown_exact q11EdgeS002G038082P06AtanUp_exact q11EdgeS002G038082P06AtanH0_exact q11EdgeS002G038082P06AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G038082P06AtanDown = N3.frac (-13326539503) (137438953472) := rfl
  have hBridge5 : q11EdgeS002G038082P06AtanUp = N3.frac (-106612316023) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G038082P06AtanH0 = N3.frac (8307035860493270185127247984212787801223693057458134497618922060640162925691134882310831433422732850561193350509797) (((3465 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_4a962f5cce3db57b
  have hBridge7 : q11EdgeS002G038082P06AtanP6 = N3.frac (31376803059186348106559512225143356858576435606885242847980282012689476706241349108690084283207839215785577290371262709441) (((1 * 2 ^ 444 : Nat) : Int)) := root158SharedFracBridge_c4939b0d4d78f836
  have hInt8 : 0 < (137438953472 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 137438953471 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-13326539503 : Int) * 1 < (0 : Int) * 137438953472 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 13326539502 rfl
  have hBridge11 : q11EdgeS002G038082P06AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (-13326539503 : Int) * (8307035860493270185127247984212787801223693057458134497618922060640162925691134882310831433422732850561193350509797 : Int) * (((3465 * 2 ^ 407 : Nat) : Int) : Int) = (-110704041547701162187750393343288836990764057269762678151205624281399292697578962586016551022282163831219538904389734909010891 : Int) * 137438953472 * ((3465 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G038082P06AtanDown * q11EdgeS002G038082P06AtanH0) = N3.frac (-110704041547701162187750393343288836990764057269762678151205624281399292697578962586016551022282163831219538904389734909010891) (((3465 * 2 ^ 407 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS002G038082P06AtanDown) = N3.frac (13326539503) (137438953472) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-13326539503) (137438953472))
  have hInt18 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (13326539503 : Int) * (31376803059186348106559512225143356858576435606885242847980282012689476706241349108690084283207839215785577290371262709441 : Int) * (((1 * 2 ^ 481 : Nat) : Int) : Int) = (418144205446098115080374593088784375013844853460091967601357452007186658598123665548972248784568708868439036937792334033356297547823 : Int) * 137438953472 * ((1 * 2 ^ 444 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS002G038082P06AtanDown) * q11EdgeS002G038082P06AtanP6) = N3.frac (418144205446098115080374593088784375013844853460091967601357452007186658598123665548972248784568708868439036937792334033356297547823) (((1 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (418144205446098115080374593088784375013844853460091967601357452007186658598123665548972248784568708868439036937792334033356297547823 : Int) * 1 * (((13 * 2 ^ 481 : Nat) : Int) : Int) = (418144205446098115080374593088784375013844853460091967601357452007186658598123665548972248784568708868439036937792334033356297547823 : Int) * ((1 * 2 ^ 481 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS002G038082P06AtanDown) * q11EdgeS002G038082P06AtanP6) / (13 : Rat)) = N3.frac (418144205446098115080374593088784375013844853460091967601357452007186658598123665548972248784568708868439036937792334033356297547823) (((13 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((3465 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt33 : ((-110704041547701162187750393343288836990764057269762678151205624281399292697578962586016551022282163831219538904389734909010891 : Int) * ((13 * 2 ^ 481 : Nat) : Int) - (418144205446098115080374593088784375013844853460091967601357452007186658598123665548972248784568708868439036937792334033356297547823 : Int) * ((3465 * 2 ^ 407 : Nat) : Int)) * (((45045 * 2 ^ 481 : Nat) : Int) : Int) = (-27184822876801224711177134520267550693373929653833104093458506775599282447104224051394189905071688040585802927642383950133790754693519109394694089767 : Int) * ((3465 * 2 ^ 407 : Nat) : Int) * ((13 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS002G038082P06AtanDown * q11EdgeS002G038082P06AtanH0) - (((-q11EdgeS002G038082P06AtanDown) * q11EdgeS002G038082P06AtanP6) / (13 : Rat))) = N3.frac (-27184822876801224711177134520267550693373929653833104093458506775599282447104224051394189905071688040585802927642383950133790754693519109394694089767) (((45045 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((3465 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt36 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt38 : ((-110704041547701162187750393343288836990764057269762678151205624281399292697578962586016551022282163831219538904389734909010891 : Int) * ((13 * 2 ^ 481 : Nat) : Int) + (418144205446098115080374593088784375013844853460091967601357452007186658598123665548972248784568708868439036937792334033356297547823 : Int) * ((3465 * 2 ^ 407 : Nat) : Int)) * (((45045 * 2 ^ 481 : Nat) : Int) : Int) = (-27184822876798326971833393060330043697443824378114258148624028338263805039961814247850104908069433662901725866489925667607811853818667950252687676377 : Int) * ((3465 * 2 ^ 407 : Nat) : Int) * ((13 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS002G038082P06AtanDown * q11EdgeS002G038082P06AtanH0) + (((-q11EdgeS002G038082P06AtanDown) * q11EdgeS002G038082P06AtanP6) / (13 : Rat))) = N3.frac (-27184822876798326971833393060330043697443824378114258148624028338263805039961814247850104908069433662901725866489925667607811853818667950252687676377) (((45045 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-106612316023 : Int) * 137438953472 - (-13326539503 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 137438953472 := rfl
  have hBridge44 : (q11EdgeS002G038082P06AtanUp - q11EdgeS002G038082P06AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt48 : ((-27184822876798326971833393060330043697443824378114258148624028338263805039961814247850104908069433662901725866489925667607811853818667950252687676377 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 481 : Nat) : Int)) * (((45045 * 2 ^ 481 : Nat) : Int) : Int) = (-27184822876542542203584208588573838299581987157411447405716526447440525930414221304623011084192650257593901805468952638031606697685729933609242776537 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS002G038082P06AtanDown * q11EdgeS002G038082P06AtanH0) + (((-q11EdgeS002G038082P06AtanDown) * q11EdgeS002G038082P06AtanP6) / (13 : Rat))) + (q11EdgeS002G038082P06AtanUp - q11EdgeS002G038082P06AtanDown)) = N3.frac (-27184822876542542203584208588573838299581987157411447405716526447440525930414221304623011084192650257593901805468952638031606697685729933609242776537) (((45045 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS002G038082P06AtanSeries.lo = N3.frac (-27184822876801224711177134520267550693373929653833104093458506775599282447104224051394189905071688040585802927642383950133790754693519109394694089767) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_a4d1f986301fb84f
  have hBridge53 : q11EdgeS002G038082P06AtanSeries.hi = N3.frac (-27184822876542542203584208588573838299581987157411447405716526447440525930414221304623011084192650257593901805468952638031606697685729933609242776537) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_d2c5d309052bf711
  have hInt54 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt56 : (-27184822876801224711177134520267550693373929653833104093458506775599282447104224051394189905071688040585802927642383950133790754693519109394694089767 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) = (-27184822876801224711177134520267550693373929653833104093458506775599282447104224051394189905071688040585802927642383950133790754693519109394694089767 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS002G038082P06AtanDown * q11EdgeS002G038082P06AtanH0) - (((-q11EdgeS002G038082P06AtanDown) * q11EdgeS002G038082P06AtanP6) / (13 : Rat))) = q11EdgeS002G038082P06AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt60 : (-27184822876542542203584208588573838299581987157411447405716526447440525930414221304623011084192650257593901805468952638031606697685729933609242776537 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) = (-27184822876542542203584208588573838299581987157411447405716526447440525930414221304623011084192650257593901805468952638031606697685729933609242776537 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS002G038082P06AtanDown * q11EdgeS002G038082P06AtanH0) + (((-q11EdgeS002G038082P06AtanDown) * q11EdgeS002G038082P06AtanP6) / (13 : Rat))) + (q11EdgeS002G038082P06AtanUp - q11EdgeS002G038082P06AtanDown)) = q11EdgeS002G038082P06AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_3167f3eab0275046 : q11EdgeS002G038082P06AtanShifted.lo = N3.frac (3978020331067935194442473583286243855963379514644187032028110470851009561161919278884459971555376461133699696225187399002144893024134862372776361279732010678350473) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS002G038082P06AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_92dca0fc5d4fcceb : q11EdgeS002G038082P06AtanShifted.hi = N3.frac (3978020331092605080855609358422204232134708887554285049979290236695748618574239000846099213801964515068290786982882720606469393437766704137107523683591546205244791) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS002G038082P06AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G038082P06AtanShifted_exact : atanS q11EdgeS002G038082P06AtanReduced = q11EdgeS002G038082P06AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G038082P06AtanReduced q11EdgeS002G038082P06AtanRatio q11EdgeS002G038082P06AtanIndex q11EdgeS002G038082P06AtanSeries q11EdgeS002G038082P06AtanShifted
    q11EdgeS002G038082P06AtanIndex_exact q11EdgeS002G038082P06AtanRatio_exact q11EdgeS002G038082P06AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS002G038082P06AtanSeries.lo = N3.frac (-27184822876801224711177134520267550693373929653833104093458506775599282447104224051394189905071688040585802927642383950133790754693519109394694089767) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_a4d1f986301fb84f
  have hBridge9 : q11EdgeS002G038082P06AtanSeries.hi = N3.frac (-27184822876542542203584208588573838299581987157411447405716526447440525930414221304623011084192650257593901805468952638031606697685729933609242776537) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_d2c5d309052bf711
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((244978663126864154172 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) + (-27184822876801224711177134520267550693373929653833104093458506775599282447104224051394189905071688040585802927642383950133790754693519109394694089767 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) = (3978020331067935194442473583286243855963379514644187032028110470851009561161919278884459971555376461133699696225187399002144893024134862372776361279732010678350473 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS002G038082P06AtanSeries.lo) = N3.frac (3978020331067935194442473583286243855963379514644187032028110470851009561161919278884459971555376461133699696225187399002144893024134862372776361279732010678350473) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((244978663126864154174 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) + (-27184822876542542203584208588573838299581987157411447405716526447440525930414221304623011084192650257593901805468952638031606697685729933609242776537 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) = (3978020331092605080855609358422204232134708887554285049979290236695748618574239000846099213801964515068290786982882720606469393437766704137107523683591546205244791 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS002G038082P06AtanSeries.hi) = N3.frac (3978020331092605080855609358422204232134708887554285049979290236695748618574239000846099213801964515068290786982882720606469393437766704137107523683591546205244791) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS002G038082P06AtanShifted.lo = N3.frac (3978020331067935194442473583286243855963379514644187032028110470851009561161919278884459971555376461133699696225187399002144893024134862372776361279732010678350473) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_3167f3eab0275046
  have hBridge21 : q11EdgeS002G038082P06AtanShifted.hi = N3.frac (3978020331092605080855609358422204232134708887554285049979290236695748618574239000846099213801964515068290786982882720606469393437766704137107523683591546205244791) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_92dca0fc5d4fcceb
  have hInt22 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (3978020331067935194442473583286243855963379514644187032028110470851009561161919278884459971555376461133699696225187399002144893024134862372776361279732010678350473 : Int) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) = (3978020331067935194442473583286243855963379514644187032028110470851009561161919278884459971555376461133699696225187399002144893024134862372776361279732010678350473 : Int) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS002G038082P06AtanSeries.lo) = q11EdgeS002G038082P06AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt27 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt28 : (3978020331092605080855609358422204232134708887554285049979290236695748618574239000846099213801964515068290786982882720606469393437766704137107523683591546205244791 : Int) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) = (3978020331092605080855609358422204232134708887554285049979290236695748618574239000846099213801964515068290786982882720606469393437766704137107523683591546205244791 : Int) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS002G038082P06AtanSeries.hi) = q11EdgeS002G038082P06AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS002G038082P06AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_52763db3df313180 : q11EdgeS002G038082P06AtanPositive.lo = N3.frac (38152271688300371518287700487445927250084892595260632345260941047042022016377758002905878590874984050336958506703060936013149194172348824753755122499158165498491529) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS002G038082P06AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_0d5e874401f39f07 : q11EdgeS002G038082P06AtanPositive.hi = N3.frac (38152271688325041404834941147157716054584339383804917275979956051664249425126033082654006242140218671004260615462784718922037602316430115416712091772976140672699767) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS002G038082P06AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G038082P06AtanPositive_exact : atanP q11EdgeS002G038082P06AtanMagnitude = q11EdgeS002G038082P06AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G038082P06AtanMagnitude q11EdgeS002G038082P06AtanReduced q11EdgeS002G038082P06AtanShifted q11EdgeS002G038082P06AtanPositive
    q11EdgeS002G038082P06AtanReduced_exact q11EdgeS002G038082P06AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G038082P06AtanMagnitude = N3.frac (1746057472243281580809) (260886698525000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (260886698525000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 260886698524999999999 rfl
  have hInt7 : (1 : Int) * 260886698525000000000 < (1746057472243281580809 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1485170773718281580808 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G038082P06AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G038082P06AtanShifted.lo = N3.frac (3978020331067935194442473583286243855963379514644187032028110470851009561161919278884459971555376461133699696225187399002144893024134862372776361279732010678350473) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_3167f3eab0275046
  have hBridge24 : q11EdgeS002G038082P06AtanShifted.hi = N3.frac (3978020331092605080855609358422204232134708887554285049979290236695748618574239000846099213801964515068290786982882720606469393437766704137107523683591546205244791) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_92dca0fc5d4fcceb
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt32 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt33 : ((157079632679489661923 : Int) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) - (3978020331092605080855609358422204232134708887554285049979290236695748618574239000846099213801964515068290786982882720606469393437766704137107523683591546205244791 : Int) * 100000000000000000000) * (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) = (38152271688300371518287700487445927250084892595260632345260941047042022016377758002905878590874984050336958506703060936013149194172348824753755122499158165498491529 : Int) * 100000000000000000000 * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G038082P06AtanShifted.hi) = N3.frac (38152271688300371518287700487445927250084892595260632345260941047042022016377758002905878590874984050336958506703060936013149194172348824753755122499158165498491529) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) - (3978020331067935194442473583286243855963379514644187032028110470851009561161919278884459971555376461133699696225187399002144893024134862372776361279732010678350473 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) = (38152271688325041404834941147157716054584339383804917275979956051664249425126033082654006242140218671004260615462784718922037602316430115416712091772976140672699767 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G038082P06AtanShifted.lo) = N3.frac (38152271688325041404834941147157716054584339383804917275979956051664249425126033082654006242140218671004260615462784718922037602316430115416712091772976140672699767) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G038082P06AtanPositive.lo = N3.frac (38152271688300371518287700487445927250084892595260632345260941047042022016377758002905878590874984050336958506703060936013149194172348824753755122499158165498491529) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_52763db3df313180
  have hBridge46 : q11EdgeS002G038082P06AtanPositive.hi = N3.frac (38152271688325041404834941147157716054584339383804917275979956051664249425126033082654006242140218671004260615462784718922037602316430115416712091772976140672699767) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_0d5e874401f39f07
  have hInt47 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt48 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt49 : (38152271688300371518287700487445927250084892595260632345260941047042022016377758002905878590874984050336958506703060936013149194172348824753755122499158165498491529 : Int) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) = (38152271688300371518287700487445927250084892595260632345260941047042022016377758002905878590874984050336958506703060936013149194172348824753755122499158165498491529 : Int) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G038082P06AtanShifted.hi) = q11EdgeS002G038082P06AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (38152271688325041404834941147157716054584339383804917275979956051664249425126033082654006242140218671004260615462784718922037602316430115416712091772976140672699767 : Int) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) = (38152271688325041404834941147157716054584339383804917275979956051664249425126033082654006242140218671004260615462784718922037602316430115416712091772976140672699767 : Int) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G038082P06AtanShifted.lo) = q11EdgeS002G038082P06AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G038082P06AtanValue_exact : atanI q11EdgeS002G038082P06AtanArgument = q11EdgeS002G038082P06AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G038082P06AtanArgument q11EdgeS002G038082P06AtanMagnitude q11EdgeS002G038082P06AtanPositive q11EdgeS002G038082P06AtanValue
    q11EdgeS002G038082P06AtanMagnitude_exact q11EdgeS002G038082P06AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G038082P06AtanArgument = N3.frac (1746057472243281580809) (260886698525000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (260886698525000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 260886698524999999999 rfl
  have hInt7 : (0 : Int) * 260886698525000000000 ≤ (1746057472243281580809 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1746057472243281580809 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G038082P06AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G038082P06AtanPositive.lo = N3.frac (38152271688300371518287700487445927250084892595260632345260941047042022016377758002905878590874984050336958506703060936013149194172348824753755122499158165498491529) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_52763db3df313180
  have hBridge10 : q11EdgeS002G038082P06AtanPositive.hi = N3.frac (38152271688325041404834941147157716054584339383804917275979956051664249425126033082654006242140218671004260615462784718922037602316430115416712091772976140672699767) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_0d5e874401f39f07
  have hInt11 : 0 < ((4295825958251953125 * 2 ^ 481) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt12 : (1564032006740 : Int) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) ≤ (38152271688300371518287700487445927250084892595260632345260941047042022016377758002905878590874984050336958506703060936013149194172348824753755122499158165498491529 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1539091704909167095618738617980445432712917519250099335517254065197663941785770328214908349721383351842624228575140789826632996768227440383515736928423523337109504 rfl
  have hInt13 : (38152271688300371518287700487445927250084892595260632345260941047042022016377758002905878590874984050336958506703060936013149194172348824753755122499158165498491529 : Int) * 1099511627776 < ((1564032006740 : Int)+1) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 25281885210256518570004744508856937120854130236247570931673817492100017861943543018327295250684308909070157317514748989898528377223460489079268263071576476662890495 rfl
  have hBridge14 : (rdn q11EdgeS002G038082P06AtanPositive.lo) = N3.frac (1564032006740) 1099511627776 := root129_rdn_cert (1564032006740 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 481) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((1564032006742 : Int)-1) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) < (38152271688325041404834941147157716054584339383804917275979956051664249425126033082654006242140218671004260615462784718922037602316430115416712091772976140672699767 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1842941904349303510916266943062834242968263400564002875879604651558417704136502912546488437770924031691127696777592947337746659671346982619950279050480458705928191 rfl
  have hInt17 : (38152271688325041404834941147157716054584339383804917275979956051664249425126033082654006242140218671004260615462784718922037602316430115416712091772976140672699767 : Int) * 1099511627776 ≤ (1564032006742 : Int) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 24978035010816382154707216183774548310598784354933667391311466905739264099592810433995715162634768229221653849312296832387414714320340946842833720949519541294071808 rfl
  have hBridge18 : (rup q11EdgeS002G038082P06AtanPositive.hi) = N3.frac (1564032006742) 1099511627776 := root129_rup_cert (1564032006742 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G038082P06AtanValue.lo = N3.frac (391008001685) (274877906944) := rfl
  have hBridge20 : q11EdgeS002G038082P06AtanValue.hi = N3.frac (782016003371) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1564032006740 : Int) * 274877906944 = (391008001685 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G038082P06AtanPositive.lo) = q11EdgeS002G038082P06AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1564032006742 : Int) * 549755813888 = (782016003371 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G038082P06AtanPositive.hi) = q11EdgeS002G038082P06AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G038082P06 : EV := ⟨⟨((-686163875491 : Rat) / 1099511627776), ((-21442621109 : Rat) / 34359738368)⟩, ⟨((741036389217 : Rat) / 2199023255552), ((741036389219 : Rat) / 2199023255552)⟩, ⟨((391008001685 : Rat) / 274877906944), ((782016003371 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS002G038082P06AtU_exact : edge q11EdgeS002G038082P06U q11EdgeS002G038082Y = q11EdgeS002G038082P06 := by
  refine q11Edge082_exact q11EdgeS002G038082P06U q11EdgeS002G038082Y q11EdgeS002G038082P06LogArgument q11EdgeS002G038082P06AtanArgument q11EdgeS002G038082P06LogValue q11EdgeS002G038082P06AtanValue q11EdgeS002G038082P06
    q11EdgeS002G038082P06LogArgument_exact q11EdgeS002G038082P06AtanArgument_exact q11EdgeS002G038082P06LogValue_exact q11EdgeS002G038082P06AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G038082P06U = N3.frac (1746057472243281580809) (1260383001005667205000) := rfl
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
  have hInt18 : (0 : Int) * 1260383001005667205000 ≤ (1746057472243281580809 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1746057472243281580809 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G038082P06U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (252076600201133441 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 252076600201133440 rfl
  have hInt22 : (0 : Int) * 252076600201133441 ≤ (52177339705000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 52177339705000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G038082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G038082P06LogValue.lo = N3.frac (741036389217) (1099511627776) := rfl
  have hBridge25 : q11EdgeS002G038082P06LogValue.hi = N3.frac (741036389219) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (741036389217 : Int) * (2199023255552 : Int) = (741036389217 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G038082P06LogValue.lo) = N3.frac (741036389217) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (741036389219 : Int) * (2199023255552 : Int) = (741036389219 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G038082P06LogValue.hi) = N3.frac (741036389219) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G038082P06AtanValue.lo = N3.frac (391008001685) (274877906944) := rfl
  have hBridge37 : q11EdgeS002G038082P06AtanValue.hi = N3.frac (782016003371) (549755813888) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((741036389217 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1457986866335 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G038082P06LogValue.lo) - (1 : Rat)) = N3.frac (-1457986866335) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1260383001005667205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (2872136300636147136933658624000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (1746057472243281580809 : Int) * (-1457986866335 : Int) * (2872136300636147136933658624000 : Int) = (-2638060997302376533430817600171 : Int) * 1260383001005667205000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS002G038082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G038082P06LogValue.lo) - (1 : Rat))) = N3.frac (-2638060997302376533430817600171) (2872136300636147136933658624000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (252076600201133441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (1082660753950735151226945536 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (52177339705000000 : Int) * (391008001685 : Int) * (1082660753950735151226945536 : Int) = (318777458301429021920703125 : Int) * 252076600201133441 * 274877906944 := rfl
  have hBridge52 : (q11EdgeS002G038082Y * q11EdgeS002G038082P06AtanValue.lo) = N3.frac (318777458301429021920703125) (1082660753950735151226945536) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (2872136300636147136933658624000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (1082660753950735151226945536 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (554322306022776397428196114432000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-2638060997302376533430817600171 : Int) * 1082660753950735151226945536 + (318777458301429021920703125 : Int) * 2872136300636147136933658624000) * (554322306022776397428196114432000 : Int) = (-345931713829027011728747796833003 : Int) * 2872136300636147136933658624000 * 1082660753950735151226945536 := rfl
  have hBridge57 : ((q11EdgeS002G038082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G038082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS002G038082Y * q11EdgeS002G038082P06AtanValue.lo)) = N3.frac (-345931713829027011728747796833003) (554322306022776397428196114432000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((741036389219 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1457986866333 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G038082P06LogValue.hi) - (1 : Rat)) = N3.frac (-1457986866333) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (1260383001005667205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (2771611530113881987140980572160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (1746057472243281580809 : Int) * (-1457986866333 : Int) * (2771611530113881987140980572160000 : Int) = (-2545728862393301239816252421003397 : Int) * 1260383001005667205000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS002G038082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G038082P06LogValue.hi) - (1 : Rat))) = N3.frac (-2545728862393301239816252421003397) (2771611530113881987140980572160000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (252076600201133441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (2165321507901470302453891072 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (52177339705000000 : Int) * (782016003371 : Int) * (2165321507901470302453891072 : Int) = (637554916603673314774296875 : Int) * 252076600201133441 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS002G038082Y * q11EdgeS002G038082P06AtanValue.hi) = N3.frac (637554916603673314774296875) (2165321507901470302453891072) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (2771611530113881987140980572160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (2165321507901470302453891072 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (2771611530113881987140980572160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-2545728862393301239816252421003397 : Int) * 2165321507901470302453891072 + (637554916603673314774296875 : Int) * 2771611530113881987140980572160000) * (2771611530113881987140980572160000 : Int) = (-1729658569140599396905152421003397 : Int) * 2771611530113881987140980572160000 * 2165321507901470302453891072 := rfl
  have hBridge77 : ((q11EdgeS002G038082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G038082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS002G038082Y * q11EdgeS002G038082P06AtanValue.hi)) = N3.frac (-1729658569140599396905152421003397) (2771611530113881987140980572160000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (554322306022776397428196114432000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-686163875491 : Int) * 554322306022776397428196114432000 ≤ (-345931713829027011728747796833003 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 201443950905757405819970017820672 rfl
  have hInt80 : (-345931713829027011728747796833003 : Int) * 1099511627776 < ((-686163875491 : Int)+1) * 554322306022776397428196114432000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 352878355117018991608226096611327 rfl
  have hBridge81 : (rdn ((q11EdgeS002G038082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G038082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS002G038082Y * q11EdgeS002G038082P06AtanValue.lo))) = N3.frac (-686163875491) 1099511627776 := root129_rdn_cert (-686163875491 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (2771611530113881987140980572160000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-686163875488 : Int)-1) * 2771611530113881987140980572160000 < (-1729658569140599396905152421003397 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 451009515535657306129933090684927 rfl
  have hInt84 : (-1729658569140599396905152421003397 : Int) * 1099511627776 ≤ (-686163875488 : Int) * 2771611530113881987140980572160000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2320602014578224681011047481475072 rfl
  have hBridge85 : (rup ((q11EdgeS002G038082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G038082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS002G038082Y * q11EdgeS002G038082P06AtanValue.hi))) = N3.frac (-686163875488) 1099511627776 := root129_rup_cert (-686163875488 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G038082P06.g.lo = N3.frac (-686163875491) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-686163875491 : Int) * 1099511627776 = (-686163875491 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G038082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G038082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS002G038082Y * q11EdgeS002G038082P06AtanValue.lo))) = q11EdgeS002G038082P06.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G038082P06.g.hi = N3.frac (-21442621109) (34359738368) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-686163875488 : Int) * 34359738368 = (-21442621109 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G038082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G038082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS002G038082Y * q11EdgeS002G038082P06AtanValue.hi))) = q11EdgeS002G038082P06.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G038082P06.l.lo = N3.frac (741036389217) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (741036389217 : Int) * 2199023255552 = (741036389217 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G038082P06LogValue.lo) = q11EdgeS002G038082P06.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G038082P06.l.hi = N3.frac (741036389219) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (741036389219 : Int) * 2199023255552 = (741036389219 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G038082P06LogValue.hi) = q11EdgeS002G038082P06.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G038082P06.a.lo = N3.frac (391008001685) (274877906944) := rfl
  have hInt107 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (391008001685 : Int) * 274877906944 = (391008001685 : Int) * 274877906944 := rfl
  have hBridge110 : q11EdgeS002G038082P06AtanValue.lo = q11EdgeS002G038082P06.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G038082P06.a.hi = N3.frac (782016003371) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (782016003371 : Int) * 549755813888 = (782016003371 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS002G038082P06AtanValue.hi = q11EdgeS002G038082P06.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G038082P06_exact : edge (q11EdgeS002G038082X - pinnedEdge 6) q11EdgeS002G038082Y = q11EdgeS002G038082P06 := by
  rw [q11EdgeS002G038082P06U_exact]
  exact q11EdgeS002G038082P06AtU_exact

end Li2Lean.P0.Q11Data
end
